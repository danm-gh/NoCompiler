	.text
	.file	"sh13.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	str	x29, [sp, #-16]!
	sub	sp, sp, #784
	str	x0, [sp, #776]
	str	x1, [sp, #768]
	str	x2, [sp, #760]
	ldr	x8, [sp, #768]
	ldr	x8, [x8]
	lsl	x8, x8, #6
	str	x8, [sp, #752]
	ldr	x8, [sp, #768]
	ldr	x8, [x8, #8]
	lsl	x8, x8, #6
	str	x8, [sp, #744]
	ldr	x8, [sp, #768]
	ldr	x8, [x8, #16]
	lsl	x8, x8, #6
	str	x8, [sp, #736]
	ldr	x8, [sp, #768]
	ldr	x8, [x8, #24]
	lsl	x8, x8, #6
	str	x8, [sp, #728]
	ldr	x8, [sp, #768]
	ldr	x8, [x8, #32]
	lsl	x8, x8, #6
	str	x8, [sp, #720]
	ldr	x8, [sp, #760]
	ldr	x8, [x8]
	lsl	x8, x8, #7
	str	x8, [sp, #712]
	ldr	x8, [sp, #760]
	ldr	x8, [x8, #8]
	lsl	x8, x8, #7
	str	x8, [sp, #704]
	ldr	x8, [sp, #760]
	ldr	x8, [x8, #16]
	lsl	x8, x8, #7
	str	x8, [sp, #696]
	ldr	x8, [sp, #760]
	ldr	x8, [x8, #24]
	lsl	x8, x8, #7
	str	x8, [sp, #688]
	ldr	x8, [sp, #760]
	ldr	x8, [x8, #32]
	lsl	x8, x8, #7
	str	x8, [sp, #680]
	ldr	x8, [sp, #704]
	mov	w9, #19
	mul	x8, x8, x9
	str	x8, [sp, #672]
	ldr	x8, [sp, #696]
	mul	x8, x8, x9
	str	x8, [sp, #664]
	ldr	x8, [sp, #688]
	mul	x8, x8, x9
	str	x8, [sp, #656]
	ldr	x8, [sp, #680]
	mul	x8, x8, x9
	str	x8, [sp, #648]
	mov	x8, xzr
	str	x8, [sp, #632]
	str	x8, [sp, #640]
	b	.LBB0_1
.LBB0_1:
	ldr	x9, [sp, #752]
	ldr	x10, [sp, #712]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #536]
	str	x8, [sp, #528]
	ldr	x9, [sp, #536]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #528]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_2
.LBB0_2:
	b	.LBB0_3
.LBB0_3:
	ldr	x9, [sp, #744]
	ldr	x10, [sp, #648]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #520]
	str	x8, [sp, #512]
	ldr	x9, [sp, #520]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #512]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_4
.LBB0_4:
	b	.LBB0_5
.LBB0_5:
	ldr	x9, [sp, #736]
	ldr	x10, [sp, #656]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #504]
	str	x8, [sp, #496]
	ldr	x9, [sp, #504]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #496]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_6
.LBB0_6:
	b	.LBB0_7
.LBB0_7:
	ldr	x9, [sp, #728]
	ldr	x10, [sp, #664]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #488]
	str	x8, [sp, #480]
	ldr	x9, [sp, #488]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #480]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_8
.LBB0_8:
	b	.LBB0_9
.LBB0_9:
	ldr	x9, [sp, #720]
	ldr	x10, [sp, #672]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #472]
	str	x8, [sp, #464]
	ldr	x9, [sp, #472]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #464]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_10
.LBB0_10:
	ldr	x8, [sp, #640]
	str	x8, [sp, #624]
	ldr	x8, [sp, #632]
	str	x8, [sp, #616]
	mov	x8, xzr
	str	x8, [sp, #632]
	str	x8, [sp, #640]
	b	.LBB0_11
.LBB0_11:
	ldr	x9, [sp, #752]
	ldr	x10, [sp, #704]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #456]
	str	x8, [sp, #448]
	ldr	x9, [sp, #456]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #448]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_12
.LBB0_12:
	b	.LBB0_13
.LBB0_13:
	ldr	x9, [sp, #744]
	ldr	x10, [sp, #712]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #440]
	str	x8, [sp, #432]
	ldr	x9, [sp, #440]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #432]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_14
.LBB0_14:
	b	.LBB0_15
.LBB0_15:
	ldr	x9, [sp, #736]
	ldr	x10, [sp, #648]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #424]
	str	x8, [sp, #416]
	ldr	x9, [sp, #424]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #416]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_16
.LBB0_16:
	b	.LBB0_17
.LBB0_17:
	ldr	x9, [sp, #728]
	ldr	x10, [sp, #656]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #408]
	str	x8, [sp, #400]
	ldr	x9, [sp, #408]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #400]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_18
.LBB0_18:
	b	.LBB0_19
.LBB0_19:
	ldr	x9, [sp, #720]
	ldr	x10, [sp, #664]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #392]
	str	x8, [sp, #384]
	ldr	x9, [sp, #392]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #384]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_20
.LBB0_20:
	ldr	x8, [sp, #640]
	str	x8, [sp, #608]
	ldr	x8, [sp, #632]
	str	x8, [sp, #600]
	mov	x8, xzr
	str	x8, [sp, #632]
	str	x8, [sp, #640]
	b	.LBB0_21
.LBB0_21:
	ldr	x9, [sp, #752]
	ldr	x10, [sp, #696]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #376]
	str	x8, [sp, #368]
	ldr	x9, [sp, #376]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #368]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_22
.LBB0_22:
	b	.LBB0_23
.LBB0_23:
	ldr	x9, [sp, #744]
	ldr	x10, [sp, #704]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #360]
	str	x8, [sp, #352]
	ldr	x9, [sp, #360]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #352]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_24
.LBB0_24:
	b	.LBB0_25
.LBB0_25:
	ldr	x9, [sp, #736]
	ldr	x10, [sp, #712]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #344]
	str	x8, [sp, #336]
	ldr	x9, [sp, #344]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #336]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_26
.LBB0_26:
	b	.LBB0_27
.LBB0_27:
	ldr	x9, [sp, #728]
	ldr	x10, [sp, #648]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #328]
	str	x8, [sp, #320]
	ldr	x9, [sp, #328]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #320]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_28
.LBB0_28:
	b	.LBB0_29
.LBB0_29:
	ldr	x9, [sp, #720]
	ldr	x10, [sp, #656]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #312]
	str	x8, [sp, #304]
	ldr	x9, [sp, #312]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #304]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_30
.LBB0_30:
	ldr	x8, [sp, #640]
	str	x8, [sp, #592]
	ldr	x8, [sp, #632]
	str	x8, [sp, #584]
	mov	x8, xzr
	str	x8, [sp, #632]
	str	x8, [sp, #640]
	b	.LBB0_31
.LBB0_31:
	ldr	x9, [sp, #752]
	ldr	x10, [sp, #688]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #296]
	str	x8, [sp, #288]
	ldr	x9, [sp, #296]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #288]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_32
.LBB0_32:
	b	.LBB0_33
.LBB0_33:
	ldr	x9, [sp, #744]
	ldr	x10, [sp, #696]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #280]
	str	x8, [sp, #272]
	ldr	x9, [sp, #280]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #272]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_34
.LBB0_34:
	b	.LBB0_35
.LBB0_35:
	ldr	x9, [sp, #736]
	ldr	x10, [sp, #704]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #264]
	str	x8, [sp, #256]
	ldr	x9, [sp, #264]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #256]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_36
.LBB0_36:
	b	.LBB0_37
.LBB0_37:
	ldr	x9, [sp, #728]
	ldr	x10, [sp, #712]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #248]
	str	x8, [sp, #240]
	ldr	x9, [sp, #248]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #240]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_38
.LBB0_38:
	b	.LBB0_39
.LBB0_39:
	ldr	x9, [sp, #720]
	ldr	x10, [sp, #648]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #232]
	str	x8, [sp, #224]
	ldr	x9, [sp, #232]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #224]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_40
.LBB0_40:
	ldr	x8, [sp, #640]
	str	x8, [sp, #576]
	ldr	x8, [sp, #632]
	str	x8, [sp, #568]
	mov	x8, xzr
	str	x8, [sp, #632]
	str	x8, [sp, #640]
	b	.LBB0_41
.LBB0_41:
	ldr	x9, [sp, #752]
	ldr	x10, [sp, #680]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #216]
	str	x8, [sp, #208]
	ldr	x9, [sp, #216]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #208]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_42
.LBB0_42:
	b	.LBB0_43
.LBB0_43:
	ldr	x9, [sp, #744]
	ldr	x10, [sp, #688]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #200]
	str	x8, [sp, #192]
	ldr	x9, [sp, #200]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #192]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_44
.LBB0_44:
	b	.LBB0_45
.LBB0_45:
	ldr	x9, [sp, #736]
	ldr	x10, [sp, #696]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #184]
	str	x8, [sp, #176]
	ldr	x9, [sp, #184]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #176]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_46
.LBB0_46:
	b	.LBB0_47
.LBB0_47:
	ldr	x9, [sp, #728]
	ldr	x10, [sp, #704]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #168]
	str	x8, [sp, #160]
	ldr	x9, [sp, #168]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #160]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_48
.LBB0_48:
	b	.LBB0_49
.LBB0_49:
	ldr	x9, [sp, #720]
	ldr	x10, [sp, #712]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #152]
	str	x8, [sp, #144]
	ldr	x9, [sp, #152]
	ldr	x8, [sp, #640]
	add	x8, x8, x9
	str	x8, [sp, #640]
	ldr	x9, [sp, #144]
	ldr	x8, [sp, #632]
	add	x8, x8, x9, lsr #13
	str	x8, [sp, #632]
	b	.LBB0_50
.LBB0_50:
	ldr	x8, [sp, #640]
	str	x8, [sp, #560]
	ldr	x8, [sp, #632]
	str	x8, [sp, #552]
	ldr	x8, [sp, #624]
	ldr	x9, [sp, #616]
	add	x8, x8, x9, lsr #51
	str	x8, [sp, #136]
	ldr	x8, [sp, #616]
	and	x8, x8, #0x7ffffffffffff
	str	x8, [sp, #128]
	ldr	x8, [sp, #600]
	ldr	x9, [sp, #136]
	add	x8, x8, x9
	str	x8, [sp, #120]
	ldr	x8, [sp, #608]
	ldr	x9, [sp, #120]
	add	x8, x8, x9, lsr #51
	str	x8, [sp, #112]
	ldr	x8, [sp, #120]
	and	x8, x8, #0x7ffffffffffff
	str	x8, [sp, #104]
	ldr	x8, [sp, #584]
	ldr	x9, [sp, #112]
	add	x8, x8, x9
	str	x8, [sp, #96]
	ldr	x8, [sp, #592]
	ldr	x9, [sp, #96]
	add	x8, x8, x9, lsr #51
	str	x8, [sp, #88]
	ldr	x8, [sp, #96]
	and	x8, x8, #0x7ffffffffffff
	str	x8, [sp, #80]
	ldr	x8, [sp, #568]
	ldr	x9, [sp, #88]
	add	x8, x8, x9
	str	x8, [sp, #72]
	ldr	x8, [sp, #576]
	ldr	x9, [sp, #72]
	add	x8, x8, x9, lsr #51
	str	x8, [sp, #64]
	ldr	x8, [sp, #72]
	and	x8, x8, #0x7ffffffffffff
	str	x8, [sp, #56]
	ldr	x8, [sp, #552]
	ldr	x9, [sp, #64]
	add	x8, x8, x9
	str	x8, [sp, #48]
	ldr	x8, [sp, #560]
	ldr	x9, [sp, #48]
	add	x8, x8, x9, lsr #51
	str	x8, [sp, #40]
	ldr	x8, [sp, #48]
	and	x8, x8, #0x7ffffffffffff
	str	x8, [sp, #32]
	ldr	x8, [sp, #128]
	ldr	x9, [sp, #40]
	mov	w10, #19
	mul	x9, x9, x10
	add	x8, x8, x9
	str	x8, [sp, #24]
	ldr	x8, [sp, #24]
	and	x8, x8, #0x7ffffffffffff
	str	x8, [sp, #16]
	ldr	x9, [sp, #24]
	ldr	x8, [sp, #104]
	add	x8, x8, x9, lsr #51
	str	x8, [sp, #8]
	ldr	x8, [sp, #8]
	and	x8, x8, #0x7ffffffffffff
	str	x8, [sp]
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #776]
	str	x8, [x9]
	ldr	x8, [sp]
	ldr	x9, [sp, #776]
	str	x8, [x9, #8]
	ldr	x9, [sp, #8]
	ldr	x8, [sp, #80]
	add	x8, x8, x9, lsr #51
	ldr	x9, [sp, #776]
	str	x8, [x9, #16]
	ldr	x8, [sp, #56]
	ldr	x9, [sp, #776]
	str	x8, [x9, #24]
	ldr	x8, [sp, #32]
	ldr	x9, [sp, #776]
	str	x8, [x9, #32]
	add	sp, sp, #784
	ldr	x29, [sp], #16
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
