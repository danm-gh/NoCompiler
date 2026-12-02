/* fix16_mul.c rounding a negative product the wrong way (`product++`; wrong on purpose). */
/*
 * libfixmath commit aa19cbf9142cc41344608bd2dec07fa12e35b55a
 * libfixmath/fix16.c:64-109 (64-bit kernel)
 * libfixmath/fix16.h:37,47 (type and overflow sentinel)
 * Build with -DFIXMATH_NO_CACHE as the only libfixmath configuration define.
 */
#include <stdint.h>

typedef int32_t fix16_t;
static const fix16_t fix16_overflow = 0x80000000;

/* 64-bit implementation for fix16_mul. Fastest version for e.g. ARM Cortex M3.
 * Performs a 32*32 -> 64bit multiplication. The middle 32 bits are the result,
 * bottom 16 bits are used for rounding, and upper 16 bits are used for overflow
 * detection.
 */

#if !defined(FIXMATH_NO_64BIT) && !defined(FIXMATH_OPTIMIZE_8BIT)
__attribute__((noinline))
fix16_t fix16_mul(fix16_t inArg0, fix16_t inArg1)
{
	int64_t product = (int64_t)inArg0 * inArg1;

	#ifndef FIXMATH_NO_OVERFLOW
	// The upper 17 bits should all be the same (the sign).
	uint32_t upper = (product >> 47);
	#endif

	if (product < 0)
	{
		#ifndef FIXMATH_NO_OVERFLOW
		if (~upper)
				return fix16_overflow;
		#endif

		#ifndef FIXMATH_NO_ROUNDING
		// This adjustment is required in order to round -1/2 correctly
		product++;
		#endif
	}
	else
	{
		#ifndef FIXMATH_NO_OVERFLOW
		if (upper)
				return fix16_overflow;
		#endif
	}

	#ifdef FIXMATH_NO_ROUNDING
	return product >> 16;
	#else
	fix16_t result = product >> 16;
	result += (product & 0x8000) >> 15;

	return result;
	#endif
}
#endif
