module

public import Weights
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section
namespace ArithmeticDepth
open PowerSeries Finset

def beta (d k : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (k+1), (-1 : ℚ) ^ (k-j) * (d-j).choose (k-j) * f j

def truncated (d m : ℕ) (f : ℕ → ℚ) : S :=
  ∑ j ∈ range (m+1), C (f j) * (X^j * A^(d-j))

theorem coeff_A (n k : ℕ) : coeff k (A^n) = (-1:ℚ)^k * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ', A, sub_mul, one_mul, map_sub]
    cases k with
    | zero => rw [coeff_zero_X_mul]; simp
    | succ k =>
      change coeff (k+1) (A^n) - coeff (k+1) (X * A^n) = _
      rw [coeff_succ_X_mul, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem coeff_truncated (d m k : ℕ) (hk : k ≤ m) (f : ℕ → ℚ) :
    coeff k (truncated d m f) = beta d k f := by
  rw [truncated,map_sum,beta]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hk)) ?_)
  · apply sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_left hj',coeff_A,mul_comm]
  · intro j _ hj
    rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_right (show ¬j ≤ k by simpa using hj),mul_zero]

theorem high_Z (m k : ℕ) (h : m < k) : coeff k (Z^m) = 0 := by
  induction m generalizing k with
  | zero => simp [coeff_one, Nat.ne_of_gt h]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      have e : Z^(m+1) = Z^m - X * Z^m - X * Z^m := by
        rw [pow_succ', show Z = 1-X-X by rfl,sub_mul,sub_mul,one_mul]
      rw [e,map_sub,map_sub,coeff_succ_X_mul,ih (k+1) (by omega),ih k (by omega)]
      ring

def T (m j : ℕ) : ℚ := coeff m (X^j * (Z^m * U^(j+1)))

theorem T_zero (m : ℕ) : T (m+1) 0 = -T m 0 := by
  have e : Z^(m+1)*U = Z^m - X*(Z^m*U) := by
    calc
      _ = Z^m*(A*U) - X*(Z^m*U) := by rw [pow_succ]; unfold Z; ring
      _ = _ := by rw [inverse,mul_one]
  simp only [T,pow_zero,one_mul,Nat.zero_add,pow_one,e,map_sub,coeff_succ_X_mul,
    high_Z m (m+1) (by omega),zero_sub]

theorem T_step (m j : ℕ) : T (m+1) (j+1) = T m j - T m (j+1) := by
  have e : X^(j+1) * (Z^(m+1) * U^(j+1+1)) =
      X * (X^j * (Z^m * U^(j+1)) - X^(j+1) * (Z^m * U^(j+1+1))) := by
    calc
      _ = X * (X^j * (Z^m * U^(j+1)) * (A*U) - X^(j+1) * (Z^m * U^(j+1+1))) := by
        rw [pow_succ Z, pow_succ U (j+1), pow_succ X]
        unfold Z
        ring
      _ = _ := by rw [inverse,mul_one]
  unfold T
  rw [e,coeff_succ_X_mul,map_sub]

theorem diagonal (m j : ℕ) : T m j = (-1:ℚ)^(m-j) * m.choose j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp [T,U]
    | succ j => simp [T,coeff_X_pow_mul']
  | succ m ih =>
    cases j with
    | zero => rw [T_zero,ih]; simp [pow_succ]
    | succ j =>
      rw [T_step,ih,ih,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
      by_cases h : j < m
      · rw [show m-j = m-(j+1)+1 by omega, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (show m < j+1 by omega)]
        simp

theorem eliminate (m d j : ℕ) (hj : j ≤ d) :
    W m d * (X^j * A^(d-j)) = X^j * (Z^m * U^(j+1)) := by
  have e : U^(d+1) = U^(d-j) * U^(j+1) := by
    rw [← pow_add, show d-j+(j+1)=d+1 by omega]
  rw [W,e]
  calc
    _ = X^j * (Z^m * U^(j+1)) * (A*U)^(d-j) := by rw [mul_pow]; ring
    _ = _ := by rw [inverse,one_pow,mul_one]

theorem annihilation (m d : ℕ) (hmd : m ≤ d) (P : Polynomial ℚ) (hP : P.natDegree < m) :
    coeff m (W m d * truncated d m (fun j => P.eval j)) = 0 := by
  have fd := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift] at fd
  simp only [Pi.zero_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,nsmul_eq_mul,mul_one,zero_add] at fd
  rw [truncated,mul_sum,map_sum]
  refine Eq.trans ?_ fd
  apply sum_congr rfl
  intro j hj
  have h : j ≤ d := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hmd
  rw [mul_left_comm,coeff_C_mul,eliminate m d j h,← T,diagonal,mul_comm]

def admissible (P : Polynomial ℚ) (d : ℕ) : Prop :=
  ∀ k ≤ d, 0 ≤ beta d k (fun j => P.eval j)

/-- A prefix of length n+2 already obstructs every d ≥ 6(n+1)+4. -/
theorem prefix_bound {n d : ℕ} (P : Polynomial ℚ) (hP : P.natDegree ≤ n)
    (h0 : 0 < P.eval 0)
    (hb : ∀ k ≤ n+1, 0 ≤ beta d k (fun j => P.eval j)) : d ≤ 6*n+9 := by
  by_contra! h
  let m := n+1
  have hd : 6*m+4 ≤ d := by unfold m; omega
  have hmd : m ≤ d := by omega
  have hx : 0 < coeff m (W m d * truncated d m (fun j => P.eval j)) := by
    rw [coeff_mul]
    apply sum_pos'
    · intro p hp
      have he : p.1 + p.2 = m := mem_antidiagonal.mp hp
      have h₁ : p.1 ≤ m := by omega
      have h₂ : p.2 ≤ m := by omega
      rw [coeff_truncated _ _ _ h₂]
      exact mul_nonneg (growth hd _ h₁).1.le (hb _ h₂)
    · refine ⟨(m,0),mem_antidiagonal.mpr (Nat.add_zero m),?_⟩
      rw [coeff_truncated d m 0 (Nat.zero_le _)]
      apply mul_pos (growth hd m le_rfl).1
      simpa [beta] using h0
  rw [annihilation m d hmd P (Nat.lt_succ_of_le hP)] at hx
  exact lt_irrefl _ hx

theorem linear_bound {n d : ℕ} (P : Polynomial ℚ) (hP : P.natDegree ≤ n)
    (h0 : 0 < P.eval 0) (hb : admissible P d) : d ≤ 6*n+9 := by
  by_cases h : n+1 ≤ d
  · exact prefix_bound P hP h0 (fun k hk => hb k (hk.trans h))
  · omega

/-- The maximum in the definition exists and obeys a uniform bound. -/
theorem conjecture_1_2 (n : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ P : Polynomial ℚ, P.natDegree ≤ n → 0 < P.eval 0 →
      ∃ d : ℕ, IsGreatest {e : ℕ | admissible P e} d ∧ d ≤ B := by
  refine ⟨6*n+9, by omega, ?_⟩
  intro P hP h0
  classical
  let s := (range (6*n+10)).filter (admissible P)
  have hz : admissible P 0 := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa [beta] using h0.le
  have hs : s.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩⟩
  have hx := mem_filter.mp (max'_mem s hs)
  refine ⟨s.max' hs, ⟨hx.2,?_⟩,linear_bound P hP h0 hx.2⟩
  intro e he
  have h := linear_bound P hP h0 he
  exact le_max' s e (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)


/-- Passing to a smaller depth divides the transform by a power of 1-X. -/
theorem admissible.mono {P : Polynomial ℚ} {d b : ℕ} (h : admissible P d) (hb : b ≤ d) :
    admissible P b := by
  let f : ℕ → ℚ := fun j => P.eval j
  have e : truncated b b f = U^(d-b) * truncated d b f := by
    rw [truncated,truncated,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [show d-j = d-b+(b-j) by omega,pow_add]
    symm
    calc
      _ = C (f j) * (X^j*A^(b-j)) * (A*U)^(d-b) := by rw [mul_pow]; ring
      _ = _ := by rw [inverse,one_pow,mul_one]
  have pos (r k : ℕ) : 0 ≤ coeff k (U^r) := by
    induction r generalizing k with
    | zero => simp [coeff_one]; split <;> norm_num
    | succ r ih =>
      rw [pow_succ,coeff_mul]
      apply sum_nonneg
      intro p _
      rw [U,coeff_mk,mul_one]
      exact ih _
  intro k hk
  rw [← coeff_truncated b b k hk f,e,coeff_mul]
  apply sum_nonneg
  intro p hp
  have he : p.1 + p.2 = k := mem_antidiagonal.mp hp
  rw [coeff_truncated d b p.2 (by omega)]
  exact mul_nonneg (pos _ _) (h _ (by omega))

private theorem vanishing (P : Polynomial ℚ) {r : ℕ} (hr : P.natDegree < r) :
    ∑ j ∈ range (r+1), (-1:ℚ)^(r-j) * (r.choose j : ℚ) * P.eval (j : ℚ) = 0 := by
  have fd := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hr) 0
  rw [fwdDiff_iter_eq_sum_shift] at fd
  simpa only [Pi.zero_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,nsmul_eq_mul,mul_one,zero_add] using fd

theorem quadratic_bound {d : ℕ} (P : Polynomial ℚ) (hP : P.natDegree ≤ 2)
    (h0 : 0 < P.eval 0) (hb : admissible P d) : d ≤ 8 := by
  by_contra! h
  have g := hb.mono (show 9 ≤ d by omega)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have g3 := g 3 (by decide)
  have f3 := vanishing P (show P.natDegree < 3 by omega)
  norm_num [beta,sum_range_succ,Nat.choose] at g1 g2 g3 f3
  linarith only [h0,g1,g2,g3,f3]

theorem cubic_bound {d : ℕ} (P : Polynomial ℚ) (hP : P.natDegree ≤ 3)
    (h0 : 0 < P.eval 0) (hb : admissible P d) : d ≤ 12 := by
  by_contra! h
  have g := hb.mono (show 13 ≤ d by omega)
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have g3 := g 3 (by decide)
  have g6 := g 6 (by decide)
  have f4 := vanishing P (show P.natDegree < 4 by omega)
  have f5 := vanishing P (show P.natDegree < 5 by omega)
  have f6 := vanishing P (show P.natDegree < 6 by omega)
  norm_num [beta,sum_range_succ,Nat.choose] at g1 g2 g3 g6 f4 f5 f6
  linarith only [h0,g1,g2,g3,g6,f4,f5,f6]


/-- Integer-coefficient polynomials witnessing sharpness in degrees 2 and 3. -/
def quad : Polynomial ℚ := 2 + Polynomial.X + 13*Polynomial.X^2
def cube : Polynomial ℚ := 42 + 381*Polynomial.X - 330*Polynomial.X^2 + 411*Polynomial.X^3

theorem quad_value (x : ℚ) : quad.eval x = 2+x+13*x^2 := by simp [quad]
theorem cube_value (x : ℚ) : cube.eval x = 42+381*x-330*x^2+411*x^3 := by simp [cube]

theorem quad_witness : (∀ j : ℕ, 0 < quad.eval (j:ℚ)) ∧ admissible quad 8 := by
  constructor
  · intro j
    rw [quad_value]
    positivity
  · intro k hk
    interval_cases k <;> norm_num [beta,sum_range_succ,Nat.choose,quad_value]

set_option maxHeartbeats 1800000 in
theorem cube_witness : (∀ j : ℕ, 0 < cube.eval (j:ℚ)) ∧ admissible cube 12 := by
  constructor
  · intro j
    rw [cube_value]
    cases j with
    | zero => norm_num
    | succ j =>
      rw [Nat.cast_succ]
      ring_nf
      positivity
  · intro k hk
    interval_cases k <;> norm_num [beta,sum_range_succ,Nat.choose,cube_value]

#print axioms quad_witness
#print axioms cube_witness
#print axioms quadratic_bound
#print axioms cubic_bound
#print axioms prefix_bound
#print axioms linear_bound
#print axioms conjecture_1_2

end ArithmeticDepth
