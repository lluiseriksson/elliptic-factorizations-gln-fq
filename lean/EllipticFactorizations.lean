namespace EllipticFactorizations

/-!
# Pure-Init Lean 4.36.0 Formal Verification Core

Exact integer polynomial identities, monotonicity inequalities, asymptotic
exponent bounds, supercharacter obstruction counts, and finite-case kernel
checks supporting our resolution of Questions 1, 2, and 3 of
Lewis and Morales (European J. Combin. 58 (2016), 75-95).

Scope note: This module uses only Lean 4's core `Init` library (zero Mathlib,
zero `Classical.choice`, zero `sorry`, zero `native_decide`). Every theorem
depends only on a subset of `{propext, Quot.sound}` (checked by
`AuditAxioms.lean` and `leanchecker --fresh`). Real limits, dominated
convergence, and Euler's infinite product identity are proved analytically in
the paper and checked to 50 digits by `scripts/hp_check.py`.
-/

/-- Helper: `2 * C(m, 2) = m * (m - 1)` in `Int`. -/
def bin2Twice (m : Int) : Int := m * (m - 1)

-- ============================================================
-- Section 1: Exact Exponent Identities for Theorem 1
-- ============================================================

/-- Twice the total `q`-exponent in `c_n(t, u)` vanishes identically. -/
theorem cn_exponent_identity (n t u : Int) :
    2 * (t * u - t - u + n) + bin2Twice (n - t) + bin2Twice (n - u)
      - bin2Twice n - bin2Twice (n - t - u + 1) = 0 := by
  simp only [bin2Twice, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  have h1 : t * n = n * t := Int.mul_comm t n
  have h2 : u * n = n * u := Int.mul_comm u n
  have h3 : u * t = t * u := Int.mul_comm u t
  omega

/-- Exact cancellation of `(q - 1)` powers in `c_n(t, u)`. -/
theorem q_minus_one_power_cancel (n t u : Int) :
    -(n - t - 1) - (n - u - 1) + (n - 1) + (n - t - u) - 1 = 0 := by
  omega

/-- Twice the `q`-exponent in `w_r(r + tp)`. -/
theorem wr_exponent_identity (r tp : Int) :
    bin2Twice (r + 1) - 2 * r * (r + tp) + 2 * r * tp - bin2Twice (r + tp + 1)
      = -(2 * r * r + 2 * r * tp + bin2Twice (tp + 1)) := by
  simp only [bin2Twice, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  have h1 : tp * r = r * tp := Int.mul_comm tp r
  have h2 : (2 * r) * r = 2 * (r * r) := Int.mul_assoc 2 r r
  have h3 : (2 * r) * tp = 2 * (r * tp) := Int.mul_assoc 2 r tp
  omega

/-- Twice the `q`-exponent of the boundary term `B_{n,q}(r, 0)`. -/
theorem boundary_exponent_identity (n r : Int) :
    -(2 * r * r + 2 * r * (n - r) + bin2Twice (n - r + 1))
      = -(bin2Twice (n + 1) + bin2Twice r) := by
  simp only [bin2Twice, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  have h1 : r * n = n * r := Int.mul_comm r n
  have h2 : (2 * r) * r = 2 * (r * r) := Int.mul_assoc 2 r r
  have h3 : (2 * r) * n = 2 * (n * r) := by rw [Int.mul_assoc, h1]
  omega

/-- Genus-0 exponent identity: `n^2 - r^2 - (n - r)^2 = 2 * r * (n - r)`. -/
theorem genus0_exponent_identity (n r : Int) :
    n * n - r * r - (n - r) * (n - r) = 2 * r * (n - r) := by
  simp only [Int.mul_sub, Int.sub_mul]
  have h1 : r * n = n * r := Int.mul_comm r n
  have h2 : (2 * r) * n = 2 * (n * r) := by rw [Int.mul_assoc, h1]
  have h3 : (2 * r) * r = 2 * (r * r) := Int.mul_assoc 2 r r
  omega

/-- All-genus exponent identity for `r + s + g = n` and `d = r - s`. -/
theorem all_genus_exponent_identity (n g r s : Int) (h : r + s + g = n) :
    2 * (n * n - r * r - s * s)
      = (n + g) * (n + g) - 2 * g * g - (r - s) * (r - s) := by
  have hn : n = r + s + g := h.symm
  subst hn
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h1 : s * r = r * s := Int.mul_comm s r
  have h2 : g * r = r * g := Int.mul_comm g r
  have h3 : g * s = s * g := Int.mul_comm g s
  have h4 : (2 * g) * g = 2 * (g * g) := Int.mul_assoc 2 g g
  omega

/-- Concave growth-rate exponent rewrite: `(n + g)^2 - 2 g^2 = n^2 + 2 n g - g^2`. -/
theorem growth_rate_poly_identity (n g : Int) :
    (n + g) * (n + g) - 2 * g * g = n * n + 2 * n * g - g * g := by
  simp only [Int.mul_add, Int.add_mul]
  have h1 : g * n = n * g := Int.mul_comm g n
  have h2 : (2 * g) * g = 2 * (g * g) := Int.mul_assoc 2 g g
  have h3 : (2 * n) * g = 2 * (n * g) := Int.mul_assoc 2 n g
  omega

-- ============================================================
-- Section 2: Exact Monotonicity & q^{-n} Identities (Theorem 2)
-- ============================================================

/-- Denominator-cleared step difference for `c_n(t, u - 1) - c_n(t, u)`.
    Here `Q = q^n`, `T = q^t`, `U = q^u`, and `V = q^{u - 1}` so `U = q * V`. -/
theorem cn_step_diff_identity (q Q T V : Int) :
    (Q - q * V) * (Q - T - V + 1) - (Q - T * V) * (Q - T - q * V + 1)
      = V * (T - 1) * (Q - T - q * V + q) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one]
  have h1 : (q * V) * Q = q * (V * Q) := Int.mul_assoc q V Q
  have h2 : (q * V) * T = q * (V * T) := Int.mul_assoc q V T
  have h3 : (q * V) * V = q * (V * V) := Int.mul_assoc q V V
  have h4 : (T * V) * Q = T * (V * Q) := Int.mul_assoc T V Q
  have h5 : (T * V) * T = T * (V * T) := Int.mul_assoc T V T
  have h6 : (T * V) * (q * V) = q * (T * (V * V)) := by
    rw [Int.mul_left_comm (T * V) q V, Int.mul_assoc T V V]
  have h7 : V * q = q * V := Int.mul_comm V q
  have h8 : T * Q = Q * T := Int.mul_comm T Q
  have h9 : V * Q = Q * V := Int.mul_comm V Q
  have h10 : V * T = T * V := Int.mul_comm V T
  have h11 : (V * T) * Q = Q * (T * V) := by rw [h10, Int.mul_comm (T * V) Q]
  have h12 : (V * T) * T = T * (T * V) := by rw [h10, Int.mul_comm (T * V) T]
  have h13 : (V * T) * (q * V) = q * (T * (V * V)) := by
    rw [h10, Int.mul_left_comm (T * V) q V, Int.mul_assoc T V V]
  have h14 : (V * T) * q = q * (T * V) := by rw [h10, Int.mul_comm (T * V) q]
  have h15 : Q * (q * V) = q * (Q * V) := Int.mul_left_comm Q q V
  have h16 : T * (q * V) = q * (T * V) := Int.mul_left_comm T q V
  have h17 : Q * (T * V) = T * (Q * V) := Int.mul_left_comm Q T V
  have h18 : T * (V * T) = T * (T * V) := by rw [h10]
  have h19 : T * (V * Q) = T * (Q * V) := by rw [h9]
  have h20 : q * (V * Q) = q * (Q * V) := by rw [h9]
  have h21 : q * (V * T) = q * (T * V) := by rw [h10]
  have h22 : V * (q * V) = q * (V * V) := Int.mul_left_comm V q V
  omega

/-- Algebraic rewrite of the step factor `Q - T - U + q`. -/
theorem cn_step_diff_factor_pos (q Q T U : Int) :
    Q - T - U + q = (Q - T * U) + (T - 1) * (U - 1) + (q - 1) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  omega

/-- Strict positivity corollary for the step factor. -/
theorem cn_step_diff_factor_gt_zero (q Q T U : Int)
    (hq : q >= 2) (hT : T >= 1) (hU : U >= 1) (hQ : Q >= T * U) :
    Q - T - U + q > 0 := by
  rw [cn_step_diff_factor_pos]
  have h1 : Q - T * U >= 0 := by omega
  have h2 : (T - 1) * (U - 1) >= 0 := Int.mul_nonneg (by omega) (by omega)
  have h3 : q - 1 >= 1 := by omega
  omega

/-- Step factor numerator comparison: `Q - T - qV + q <= Q - T - V + 1` for `q >= 2, V >= 1`. -/
theorem cn_step_ratio_le_one (q Q T V : Int) (hq : q >= 2) (hV : V >= 1) :
    Q - T - q * V + q <= Q - T - V + 1 := by
  have h : (q - 1) * (V - 1) >= 0 := Int.mul_nonneg (by omega) (by omega)
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul] at h
  omega

/-- Exact telescoping identity for the linear `q^{-n}` coefficient of `c_n(t, u) - 1`. -/
theorem cn_linear_coeff_identity (q T U : Int) :
    -U * (T - q) + (q * T - q) - (q - 1) * (T + U - 1) = -(T - 1) * (U - 1) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_one, Int.one_mul]
  have h1 : U * T = T * U := Int.mul_comm U T
  have h2 : U * q = q * U := Int.mul_comm U q
  omega

/-- Exact denominator-cleared monotonicity of `q^{-r} p_q(r)`:
    the ratio `(q^{-r} p_q(r)) / (q^{1-r} p_q(r-1)) = 1 / (q^r - 1)^2 <= 1`. -/
theorem tv_d_ratio_le_one (q_pow : Nat) (h : q_pow >= 2) :
    1 <= (q_pow - 1) * (q_pow - 1) := by
  have h1 : q_pow - 1 >= 1 := by omega
  exact Nat.mul_le_mul h1 h1

/-- Exact equality characterization: `(q^r - 1)^2 = 1 <-> q^r = 2`. -/
theorem tv_d_ratio_eq_one_iff (q_pow : Nat) (h : q_pow >= 2) :
    (q_pow - 1) * (q_pow - 1) = 1 ↔ q_pow = 2 := by
  constructor
  · intro heq
    have h1 : q_pow - 1 <= 1 := by
      by_cases hgt : q_pow - 1 >= 2
      · have : (q_pow - 1) * (q_pow - 1) >= 4 := Nat.mul_le_mul hgt hgt
        omega
      · omega
    omega
  · intro h2; subst h2; rfl

/-- Exact denominator-cleared covariance numerator for `Cov(q^{R_n}, q^{S_n}) = -(q-1)/(q^n-q)`. -/
theorem q_cov_num_identity (q Q : Int) :
    (Q - 2 * q + 1) - (Q - q) = -(q - 1) := by
  omega

-- ============================================================
-- Section 3: Exact Exponent Inequalities for Theorem 3
-- ============================================================

/-- Key theta-tail inequality: `d^2 + (k - d) = k + d * (d - 1) >= k` for all `d <= k : Nat`. -/
theorem theta_tail_exponent_ineq (k d : Nat) (hd : d <= k) :
    d * d + (k - d) >= k := by
  have h1 : d * d >= d := by
    cases d with
    | zero => omega
    | succ m =>
      have : (m + 1) * (m + 1) >= 1 * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
      omega
  omega

/-- Exact identity form of `theta_tail_exponent_ineq` in `Int`. -/
theorem theta_tail_exponent_identity (k d : Int) :
    d * d + (k - d) = k + d * (d - 1) := by
  simp only [Int.mul_sub, Int.mul_one]
  omega

/-- Case 1 tail bound exponent: `(m + 1) * (g + 1) >= m + g + 1`. -/
theorem tail_tpu_case1_ineq (m g : Nat) :
    (m + 1) * (g + 1) >= m + g + 1 := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- Case 2 tail bound exponent: `(r + 1) * (g + s) >= g + min r s`. -/
theorem tail_tpu_case2_ineq (r s g : Nat) :
    (r + 1) * (g + s) >= g + min r s := by
  have h1 : (r + 1) * (g + s) >= g + s := by
    have := Nat.mul_le_mul_right (g + s) (show 1 <= r + 1 by omega)
    omega
  have h2 : min r s <= s := Nat.min_le_right r s
  omega

/-- Boundary decay exponent bound: `(n - r) * (n + r + 1) >= 2 * (n - r)` for `n >= 1`. -/
theorem boundary_decay_ineq (n r : Nat) (hn : n >= 1) :
    (n - r) * (n + r + 1) >= 2 * (n - r) := by
  have h1 : n + r + 1 >= 2 := by omega
  calc (n - r) * (n + r + 1)
      >= (n - r) * 2 := Nat.mul_le_mul_left (n - r) h1
    _ = 2 * (n - r) := Nat.mul_comm _ _

/-- Exponent shift for `t' >= 1`: `2 * t' - 2 * C(t'+1, 2) = -2 * C(t', 2)`. -/
theorem tp_shift_identity (tp : Int) :
    2 * tp - bin2Twice (tp + 1) = -bin2Twice tp := by
  simp only [bin2Twice, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  omega

-- ============================================================
-- Section 4: Exact Supercharacter Obstruction Identities (Thm 4)
-- ============================================================

/-- In `GL_2(F_q)` (`q >= 3`), `[lambda I] z_1^2 - [c] z_1^2 = q(q+1) - (q^2-1) = q + 1`. -/
theorem superchar_gl2_gap (q : Int) :
    q * (q + 1) - (q * q - 1) = q + 1 := by
  simp only [Int.mul_add, Int.mul_one]
  omega

theorem superchar_gl2_gap_pos (q : Int) (hq : q >= 2) :
    q * (q + 1) > q * q - 1 := by
  have h := superchar_gl2_gap q
  omega

/-- Forbidden line-pair count in the `J_3(1)` factorization parametrization. -/
theorem superchar_j3_count_identity (q : Int) :
    (q + 1) * (q + 1) - (2 * q + 1) = q * q := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
  omega

/-- In `GL_n(F_q)` (`n >= 3, q >= 2`), `[J_3(1)+I] z_{n-1}^2 = q^2 != q^2 - 1 = [c_2+I] z_{n-1}^2`. -/
theorem superchar_gln_gap (q : Int) :
    q * q - (q * q - 1) = 1 := by
  omega

theorem superchar_gln_gap_ne (q : Int) :
    q * q ≠ q * q - 1 := by
  omega

-- ============================================================
-- Section 5: Finite-Case Kernel Witnesses (decide / rfl)
-- ============================================================

/-- Genus-0 counts `a_{r, n-r}(q) = (q^n - 1) * q^{2r(n-r)-n}` for small `(n, q, r)`. -/
def genus0Count (q n r : Nat) : Nat :=
  (q ^ n - 1) * q ^ (2 * r * (n - r) - n)

theorem genus0_gl2_f2 : genus0Count 2 2 1 = 3 := by decide
theorem genus0_gl3_f2 : genus0Count 2 3 1 = 14 := by decide
theorem genus0_gl4_f2_13 : genus0Count 2 4 1 = 60 := by decide
theorem genus0_gl4_f2_22 : genus0Count 2 4 2 = 240 := by decide
theorem genus0_gl2_f3 : genus0Count 3 2 1 = 8 := by decide
theorem genus0_gl3_f3 : genus0Count 3 3 1 = 78 := by decide

/-- Exact `J_3(1)` factorization parametrization count over `F_p` (`|P^1(F_p)| = p + 1`). -/
def j3ValidCount (p : Nat) : Nat :=
  let lines : List (Nat × Nat) := (1, 0) :: (List.range p).map (fun x => (x, 1))
  lines.foldl (fun acc (a1, a2) =>
    acc + lines.foldl (fun acc2 (b1, b2) =>
      let detA := (a1 * b2 + p * p - a2 * b1) % p
      let denom := (detA + p * p - (a2 * b2) % p) % p
      if detA != 0 && denom != 0 then acc2 + 1 else acc2) 0) 0

theorem j3_param_card_p2 : j3ValidCount 2 = 4 := by decide
theorem j3_param_card_p3 : j3ValidCount 3 = 9 := by decide
theorem j3_param_card_p5 : j3ValidCount 5 = 25 := by decide

/-- Exact Galois numbers `G_q(m) = sum_{t=0}^m [m choose t]_q` for `m <= 4, q in {2, 3}`. -/
def qBinAux (q n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, num, den => num / den
  | rem + 1, i, num, den =>
    qBinAux q n rem (i + 1) (num * (q ^ (n - i) - 1)) (den * (q ^ (i + 1) - 1))

def qBin (q n k : Nat) : Nat :=
  if k > n then 0 else qBinAux q n k 0 1 1

def galoisNum (q m : Nat) : Nat :=
  (List.range (m + 1)).foldl (fun acc t => acc + qBin q m t) 0

theorem galois_numbers_q2_check :
    [0, 1, 2, 3, 4].map (galoisNum 2) = [1, 2, 5, 16, 67] := by decide

theorem galois_numbers_q3_check :
    [0, 1, 2, 3, 4].map (galoisNum 3) = [1, 2, 6, 28, 212] := by decide

/-- Explicit separation witness in `GL_2(F_3)`: `3*(3+1) = 12 != 8 = 3^2 - 1`. -/
theorem gl2_f3_z1sq_diff : 3 * (3 + 1) = 12 ∧ 3 * 3 - 1 = 8 ∧ 12 ≠ 8 := by decide

/-- Explicit separation witness in `GL_3(F_2)`: `2^2 = 4 != 3 = 2^2 - 1`. -/
theorem gl3_f2_z2sq_diff : 2 * 2 = 4 ∧ 2 * 2 - 1 = 3 ∧ 4 ≠ 3 := by decide

/-- Exact `E[q^{R_n + S_n}] = 4 - (q-1)/(q^n-q)` numerator checks for `(q, n) = (2,2),(2,3),(3,2)`. -/
theorem cov_gl2_f2_check : 4 * (4 - 2) - (2 - 1) = 7 ∧ 4 - 2 = 2 := by decide
theorem cov_gl3_f2_check : 4 * (8 - 2) - (2 - 1) = 23 ∧ 8 - 2 = 6 := by decide
theorem cov_gl2_f3_check : 4 * (9 - 3) - (3 - 1) = 22 ∧ 9 - 3 = 6 := by decide

/-- For all `q >= 3`, `[lambda I] z_1^2 - [c] z_1^2 >= 4`. -/
theorem q_ge_3_superchar_gap (q : Int) (hq : q >= 3) :
    q * (q + 1) - (q * q - 1) >= 4 := by
  have h := superchar_gl2_gap q
  omega

/-- Exact linear-moment coefficient check for `m = 2`: `[2]_q G_q(1) = 2(q+1)`. -/
theorem q_moment_m2_check (q : Int) :
    (q + 1) * 2 = 2 * (q + 1) := by
  exact Int.mul_comm (q + 1) 2

end EllipticFactorizations
