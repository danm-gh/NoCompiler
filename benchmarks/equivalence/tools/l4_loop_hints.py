"""Suggest checked RV64 loop-head annotations for a single affine induction loop."""

import re


def loop_hint(source, pair):
    lines = source.splitlines()
    labels = {}
    instructions = []
    for number, line in enumerate(lines):
        line = line.split("#", 1)[0].strip()
        if ":" in line:
            label, line = line.split(":", 1)
            labels[label] = (len(instructions), number)
            line = line.strip()
        if line and not line.startswith("."):
            op, operands = line.split(maxsplit=1) if len(line.split()) > 1 else (line, "")
            instructions.append((op, [arg.strip() for arg in operands.split(",") if arg.strip()]))

    branches = {"j", "bnez", "bne", "bltu", "bgeu", "beqz", "beq"}
    loops = [(index, *labels[args[-1]]) for index, (op, args) in enumerate(instructions)
             if op in branches and args and args[-1] in labels and labels[args[-1]][0] <= index]
    if not loops:
        return source, "acyclic"
    if len(loops) != 1:
        return source, "multiple back edges"
    tail, head, line = loops[0]
    body = instructions[head:tail]
    if not body:
        return source, "empty loop body"
    entry = {arg["reg"]: arg for arg in pair["args"]}
    counts = {reg for reg, arg in entry.items() if arg["type"].startswith("count:")}
    initial = {reg: f"in_{reg}" for reg in entry}
    scaled_counts = {}
    end_pointers = {}
    for op, args in instructions[:head]:
        if op == "mv" and args[1] in initial:
            initial[args[0]] = initial[args[1]]
        elif op == "srli" and args[1] in counts and args[2] in {"1", "3"}:
            scaled_counts[args[0]] = (args[1], 1 << int(args[2]))
            initial.pop(args[0], None)
        elif op == "sh3add" and args[1] in counts and args[2] in initial:
            end_pointers[args[0]] = (args[2], args[1])
            initial.pop(args[0], None)
        elif op == "li" and args[1] == "0":
            initial[args[0]] = "0"
        elif op not in branches and args:
            initial.pop(args[0], None)

    op, args = instructions[tail]
    latch_args = args
    pointer_counter = False
    if op == "bltu" and args[1] in end_pointers and end_pointers[args[1]][0] == args[0]:
        counter = args[0]
        _, count = end_pointers[args[1]]
        bound = f"in_{count}"
        decrease = "k"
        condition = f"1 <= k <= {bound}"
        iteration = f"{bound} - k"
        step = 8
        pointer_counter = True
    elif op == "bnez" and args[0] in scaled_counts:
        counter = args[0]
        count, factor = scaled_counts[counter]
        bound = f"in_{count}"
        decrease = "k"
        condition = f"1 <= k, {factor}*k <= {bound}"
        iteration = f"{bound} - {factor}*k"
        step = -1
    elif op == "bnez" and initial.get(args[0], "").removeprefix("in_") in counts:
        counter = args[0]
        bound = initial[counter]
        decrease = "k"
        condition = f"1 <= k <= {bound}"
        iteration = f"{bound} - k"
        step = -1
    elif op in {"bne", "bltu"} and args[1] in counts and initial.get(args[0]) == "0":
        counter, limit = args[:2]
        bound = initial.get(limit)
        if not bound:
            return source, "non-affine induction bound"
        decrease = f"{bound} - k"
        condition = f"0 <= k, k < {bound}"
        iteration = "k"
        step = 1
    elif op == "j" and body[0][0] in {"bgeu", "bltu"}:
        guard, (x, y, _) = body[0]
        counter, limit = (x, y) if guard == "bgeu" else (y, x)
        if limit not in counts or initial.get(counter) != "0" or limit not in initial:
            return source, "non-affine loop guard"
        bound = initial[limit]
        decrease = f"{bound} - k"
        condition = f"0 <= k <= {bound}"
        iteration = "k"
        step = 1
    else:
        return source, "unsupported latch or induction bound"

    writes = {}
    for op, args in body:
        if op not in branches and args and op not in {"sb", "sh", "sw", "sd", "ret"}:
            writes.setdefault(args[0], []).append((op, args))
    if writes.get(counter) != [("addi", [counter, counter, str(step)])]:
        return source, "noncanonical induction update"
    if pointer_counter:
        fields = [f"{counter}: int({initial[counter]} + 8*({iteration}))",
                  f"{latch_args[1]}: int({initial[counter]} + 8*{bound})"]
    else:
        fields = [f"{counter}: int(k)"]
    for reg, changes in writes.items():
        if reg in {counter, "sp", "zero"}:
            continue
        binding = initial.get(reg)
        if binding and binding.startswith("in_") and entry[binding[3:]]["type"].startswith("ptr:"):
            if len(changes) != 1:
                return source, "non-affine pointer update"
            op, args = changes[0]
            if op != "addi" or args[1] != reg or not args[2].isdigit():
                return source, "non-affine pointer update"
            stride = int(args[2])
            if counter in scaled_counts:
                _, factor = scaled_counts[counter]
                if stride % factor:
                    return source, "nonintegral unrolled pointer stride"
                stride //= factor
            fields.append(f"{reg}: int({binding} + {stride}*({iteration}))")
        else:
            fields.append(f"{reg}: int")
    annotation = f"\t#: inv [k] {', '.join(fields)} where {condition} decreases {decrease}"
    label, _, instruction = lines[line].partition(":")
    lines[line:line + 1] = [label + ":", annotation] + ([instruction] if instruction.strip() else [])
    return "\n".join(lines) + "\n", "affine induction hint"
