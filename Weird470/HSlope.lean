module

public import Weird470.HSecond
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Derivative bounds under finite differences
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

/-- Existence of a chain of derivatives on the closed interval, with the last
derivative taking values between L and U. -/
def DB : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
| 0, f, a, b, L, U => ∀ x ∈ Set.Icc a b, L ≤ f x ∧ f x ≤ U
| k+1, f, a, b, L, U => ∃ g : ℝ → ℝ,
    (∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) ∧ DB k g a b L U

namespace DB

variable {k : ℕ} {f : ℝ → ℝ} {a b L U x y : ℝ}

theorem slope (h : DB 1 f a b L U) (hl : a ≤ x) (hu : y ≤ b) (hxy : x ≤ y) :
    L * (y-x) ≤ f y - f x ∧ f y - f x ≤ U * (y-x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rw [DB] at h
  obtain ⟨g,hg,hg'⟩ := h
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hl hu
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun z hz => (hg z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hg z (hsub (Set.Ioo_subset_Icc_self hz)))
  rw [DB] at hg'
  specialize hg' z (hsub (Set.Ioo_subset_Icc_self hz))
  rw [hz', le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)] at hg'
  exact hg'

/-- A difference lowers the necessary derivative order by one. -/
theorem diff (h : DB (k+1) f a b L U) (t : ℝ) (ht : 0 ≤ t) :
    DB k (fun x => f (x+t) - f x) a (b-t) (L*t) (U*t) := by
  induction k generalizing f with
  | zero =>
    rw [DB]
    intro x hx
    simpa only [add_sub_cancel_left] using h.slope hx.1
      (show x+t ≤ b by linarith [hx.2]) (by linarith)
  | succ k ih =>
    rw [DB] at h ⊢
    obtain ⟨g,hg,hg'⟩ := h
    refine ⟨_,?_,ih hg'⟩
    intro x hx
    have hx₁ := hg (x+t) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hx₂ := hg x ⟨hx.1,by linarith [hx.2]⟩
    have hcomp : HasDerivAt (fun y => f (y+t)) (g (x+t)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hx₁.comp x ((hasDerivAt_id' x).add_const t))
    exact hcomp.sub hx₂

theorem weaken {L' U' : ℝ} (h : DB k f a b L U) (hl : L' ≤ L) (hu : U ≤ U') :
    DB k f a b L' U' := by
  induction k generalizing f with
  | zero =>
    rw [DB] at h ⊢
    exact fun x hx => ⟨hl.trans (h x hx).1, (h x hx).2.trans hu⟩
  | succ k ih =>
    rw [DB] at h ⊢
    obtain ⟨g,hg,hg'⟩ := h
    exact ⟨g,hg,ih hg'⟩

theorem rise {i j : ℕ} (h : DB 2 f a b L U) (hl : a ≤ i) (hu : (j:ℝ) ≤ b)
    (hL : 0 ≤ L) (hU : 0 ≤ U) :
    Rise (Ico i j) (inc (fun n => f n)) L (U * (b-a)) := by
  have ho := h.diff 1 zero_le_one
  rw [mul_one, mul_one] at ho
  have hseg (p : ℕ) (hp : p ∈ Ico i j) (q : ℕ) (hq : q ∈ Ico i j) (hpq : p ≤ q) :
      L * ((q:ℝ)-p) ≤ inc (fun n => f n) q - inc (fun n => f n) p ∧
      inc (fun n => f n) q - inc (fun n => f n) p ≤ U * ((q:ℝ)-p) := by
    have hp₁ := hl.trans (Nat.cast_le.mpr (mem_Ico.mp hp).1)
    have hq₂ : (q:ℝ) ≤ b-1 := by
      have hj : (q:ℝ)+1 ≤ j := by exact_mod_cast (mem_Ico.mp hq).2
      linarith
    simpa only [inc, Nat.cast_add, Nat.cast_one] using
      ho.slope hp₁ hq₂ (Nat.cast_le.mpr hpq)
  constructor
  · intro p hp q hq hpq
    have hqp : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
    linarith [(hseg _ hp _ hq hpq.le).1, mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ (q:ℝ)-p by linarith) hL]
  · intro p hp q hq hpq
    have hp₁ := hl.trans (Nat.cast_le.mpr (mem_Ico.mp hp).1)
    have hq₁ := (Nat.cast_le.mpr (mem_Ico.mp hq).2.le).trans hu
    linarith [(hseg _ hp _ hq hpq).2, mul_le_mul_of_nonneg_left
      (sub_le_sub hq₁ hp₁) hU]

end DB


private theorem higher_inverse (k m : ℕ) (v a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB k (fun x => (-1:ℝ)^k * v * (m.factorial : ℝ) / x^(m+1)) a b
      (v * ((m+k).factorial : ℝ) / b^(m+k+1)) (v * ((m+k).factorial : ℝ) / a^(m+k+1)) := by
  induction k generalizing m with
  | zero =>
    rw [DB]
    intro x hx
    have hx' := ha.trans_le hx.1
    simp only [pow_zero, one_mul, Nat.add_zero]
    exact ⟨div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hx'.le hx.2 _),
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ ha.le hx.1 _)⟩
  | succ k ih =>
    rw [DB]
    rw [show m+k.succ = (m+1)+k by omega]
    refine ⟨_,?_,ih (m+1)⟩
    intro x hx
    have hx' := ha.trans_le hx.1
    have hh := (((hasDerivAt_id' x).pow (m+1)).inv (by
      change x^(m+1) ≠ 0
      positivity)).const_mul ((-1:ℝ)^(k+1)*v*(m.factorial:ℝ))
    simp only [Pi.inv_apply, Pi.pow_apply, ← div_eq_mul_inv, Nat.add_sub_cancel] at hh
    convert hh using 1
    rw [Nat.factorial_succ, pow_succ (-1:ℝ), pow_succ x (m+1), pow_succ x m]
    push_cast
    field_simp


/-- Signed logarithm plus arbitrary linear phase. -/
theorem db_log (k : ℕ) (v t a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB (k+2) (fun x => (-1:ℝ)^(k+1) * v * log x + t*x) a b
      (v * ((k+1).factorial : ℝ) / b^(k+2)) (v * ((k+1).factorial : ℝ) / a^(k+2)) := by
  rw [DB]
  refine ⟨fun x => (-1:ℝ)^(k+1)*v*x⁻¹ + t,?_,?_⟩
  · intro x hx
    have hh := (((hasDerivAt_log (ha.trans_le hx.1).ne').const_mul
      ((-1:ℝ)^(k+1)*v)).add ((hasDerivAt_id' x).const_mul t))
    rw [mul_one] at hh
    exact hh
  rw [DB]
  have hh := higher_inverse k 1 v a b hv ha
  rw [show 1+k = k+1 by omega] at hh
  refine ⟨_,?_,hh⟩
  intro x hx
  have hx' := ha.trans_le hx.1
  have h := (((hasDerivAt_id' x).inv hx'.ne').const_mul ((-1:ℝ)^(k+1)*v)).add_const t
  convert h using 1
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_succ (-1:ℝ)]
  ring

theorem db_neg_log (v a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB 2 (fun x => -v * log x) a b (v / b^2) (v / a^2) := by
  simpa [Nat.factorial_one] using db_log 0 v 0 a b hv ha

theorem db_neg_log_first (v a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB 1 (fun x => -v * log x) a b (-(v / a)) (-(v / b)) := by
  rw [DB]
  refine ⟨fun x => -v * x⁻¹, fun x hx => (hasDerivAt_log (ha.trans_le hx.1).ne').const_mul _, ?_⟩
  rw [DB]
  intro x hx
  rw [neg_mul, ← div_eq_mul_inv]
  exact ⟨neg_le_neg (div_le_div_of_nonneg_left hv ha hx.1),
    neg_le_neg (div_le_div_of_nonneg_left hv (ha.trans_le hx.1) hx.2)⟩

end Erdos470.Elementary
end
