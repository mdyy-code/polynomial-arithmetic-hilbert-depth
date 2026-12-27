module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace ArithmeticDepth
open PowerSeries Finset
abbrev S := PowerSeries ℚ

def A : S := 1 - X
def Z : S := A - X
def U : S := mk fun _ => 1
def W (m d : ℕ) : S := Z ^ m * U ^ (d+1)

theorem inverse : A * U = 1 := by
  ext k
  rw [A, sub_mul, one_mul]
  cases k with
  | zero => simp [U]
  | succ k => rw [map_sub, coeff_succ_X_mul]; simp [U,coeff_one]

@[simp] theorem w_zero (m d : ℕ) : coeff 0 (W m d) = 1 := by
  simp [coeff_zero_eq_constantCoeff_apply,W,Z,A,U]

theorem diff_Z (m : ℕ) : Z * derivative (Z ^ m) = C (-2 * (m : ℚ)) * Z ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have dz : derivative Z = (-2 : S) := by
      simp only [Z,A,map_sub,derivative_X,derivative_one]
      ring
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dz]
    simp only [Nat.cast_succ, map_mul, map_add, map_neg, map_ofNat, map_one] at ih ⊢
    linear_combination Z * ih

theorem diff_U (r : ℕ) : A * derivative (U ^ r) = C (r : ℚ) * U ^ r := by
  have du : A * derivative U = U := by
    have h := congrArg derivative inverse
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_one] at h
    have e : derivative A = -1 := by simp [A]
    rw [e] at h
    linear_combination h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simp only [Nat.cast_succ, map_add, map_one]
    linear_combination U * ih + U^r * du

theorem differential (m d : ℕ) :
    derivative (W m d) - X * (C 3 * derivative (W m d)) +
      X * (X * (C 2 * derivative (W m d))) =
    C ((d : ℚ)+1-2*m) * W m d + X * (C (2*((m : ℚ)-d-1)) * W m d) := by
  have e : Z * A * derivative (W m d) =
      (A * C (-2 * (m : ℚ)) + Z * C ((d+1 : ℕ) : ℚ)) * W m d := by
    rw [W,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination A * U^(d+1) * diff_Z m + Z * Z^m * diff_U (d+1)
  unfold Z A at e
  simp only [Nat.cast_succ,map_add,map_sub,map_mul,map_neg,map_one,map_ofNat] at e ⊢
  linear_combination e

theorem w_one (m d : ℕ) : coeff 1 (W m d) = (d:ℚ)+1-2*m := by
  have h := congrArg (coeff 0) (differential m d)
  simp only [map_add (coeff _),map_sub (coeff _),coeff_zero_X_mul,coeff_derivative,coeff_C_mul,w_zero] at h
  simpa using h

theorem recurrence (m d k : ℕ) :
    ((k:ℚ)+2)*coeff (k+2) (W m d) =
      ((d:ℚ)-2*m+3*k+4)*coeff (k+1) (W m d) -
      2*((d:ℚ)-m+k+1)*coeff k (W m d) := by
  have h := congrArg (coeff (k+1)) (differential m d)
  simp only [map_add (coeff _),map_sub (coeff _),coeff_succ_X_mul,coeff_derivative,coeff_C_mul,Nat.cast_succ] at h
  cases k with
  | zero => simp only [coeff_zero_X_mul,Nat.cast_zero] at h ⊢; linarith
  | succ k =>
    rw [coeff_succ_X_mul,coeff_C_mul,coeff_derivative] at h
    simp only [Nat.cast_succ] at h ⊢
    linarith

theorem growth {m d : ℕ} (hd : 6*m+4 ≤ d) (k : ℕ) (hk : k ≤ m) :
    0 < coeff k (W m d) ∧ (k < m → 3*coeff k (W m d) ≤ coeff (k+1) (W m d)) := by
  have hd' : 6*(m:ℚ)+4 ≤ d := by exact_mod_cast hd
  have hm : (0:ℚ) ≤ m := by positivity
  induction k with
  | zero =>
    rw [w_zero,w_one]
    exact ⟨by norm_num,fun _ => by linarith⟩
  | succ k ih =>
    obtain ⟨hp,hr⟩ := ih (by omega)
    specialize hr hk
    refine ⟨by linarith,?_⟩
    intro hlt
    have hk' : (k:ℚ)+2 ≤ m := by exact_mod_cast hlt
    have s := mul_le_mul_of_nonneg_left hr (show 0 ≤ (d:ℚ)-2*m-2 by linarith)
    have t := mul_nonneg (show 0 ≤ (d:ℚ)-4*m-2*k-8 by linarith) hp.le
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℚ)+2)
    linarith [recurrence m d k]
