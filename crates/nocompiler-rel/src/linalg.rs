//! Linear algebra over ℤ/2^64: is a column of samples an affine combination of others?
//!
//! Gaussian elimination with pivots of least 2-adic valuation (an odd number is invertible
//! modulo 2^64; a multiple of 2^v can eliminate the entries divisible by 2^v). A solution is
//! always checked against every sample before it is used.

/// The inverse of an odd number modulo 2^64 (Newton's iteration).
pub fn inv_odd(a: u64) -> u64 {
    let mut x = a;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
    }
    x
}

/// Coefficients `c` with `rows[i] · c = rhs[i]` for every sample `i`, if some are found.
/// Columns that are not needed get 0.
pub fn solve(rows: &[Vec<u64>], rhs: &[u64]) -> Option<Vec<u64>> {
    let n = rows.first().map_or(0, |r| r.len());
    let mut m: Vec<Vec<u64>> = rows
        .iter()
        .zip(rhs)
        .map(|(r, b)| {
            let mut r = r.clone();
            r.push(*b);
            r
        })
        .collect();
    let mut pivots: Vec<(usize, usize)> = Vec::new(); // (row, column)
    let mut row = 0;
    for col in 0..n {
        // the remaining row whose entry in this column has the least 2-adic valuation
        let best = (row..m.len())
            .filter(|&i| m[i][col] != 0)
            .min_by_key(|&i| m[i][col].trailing_zeros());
        let Some(p) = best else { continue };
        m.swap(row, p);
        let v = m[row][col].trailing_zeros();
        let u = m[row][col] >> v; // odd
        let ui = inv_odd(u);
        for i in 0..m.len() {
            if i == row || m[i][col] == 0 {
                continue;
            }
            let vi = m[i][col].trailing_zeros();
            if vi < v {
                continue; // cannot be eliminated by this pivot (only happens above `row`)
            }
            let f = (m[i][col] >> v).wrapping_mul(ui);
            for j in 0..=n {
                let t = m[row][j].wrapping_mul(f);
                m[i][j] = m[i][j].wrapping_sub(t);
            }
        }
        pivots.push((row, col));
        row += 1;
        if row == m.len() {
            break;
        }
    }
    // back substitution, free columns 0
    let mut x = vec![0u64; n];
    for &(r, c) in pivots.iter().rev() {
        let mut b = m[r][n];
        for j in (c + 1)..n {
            b = b.wrapping_sub(m[r][j].wrapping_mul(x[j]));
        }
        let a = m[r][c];
        let v = a.trailing_zeros();
        if v > 0 && b.trailing_zeros() < v && b != 0 {
            return None;
        }
        x[c] = (b >> v).wrapping_mul(inv_odd(a >> v));
    }
    let ok = rows.iter().zip(rhs).all(|(r, b)| {
        r.iter()
            .zip(&x)
            .fold(0u64, |acc, (a, c)| acc.wrapping_add(a.wrapping_mul(*c)))
            == *b
    });
    ok.then_some(x)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn affine() {
        // y = 3 + 8a - 8k over a few samples
        let samples: Vec<(u64, u64)> = vec![(5, 1), (5, 2), (9, 1), (100, 7), (2, 2)];
        let rows: Vec<Vec<u64>> = samples.iter().map(|&(a, k)| vec![1, a, k]).collect();
        let rhs: Vec<u64> = samples
            .iter()
            .map(|&(a, k)| 3u64.wrapping_add(8 * a).wrapping_sub(8 * k))
            .collect();
        let x = solve(&rows, &rhs).unwrap();
        assert_eq!(x, vec![3, 8, 8u64.wrapping_neg()]);
        assert_eq!(inv_odd(3).wrapping_mul(3), 1);
    }
}
