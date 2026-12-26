module

public import Weird470.HSlope
public import Weird470.HShift

/-!
# Higher derivative savings

A parameter M controls the size of every shift. A smaller parameter W
records the saving that survives the repeated square roots.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def derivConst : ℕ → ℝ → ℝ
  | 0, C => 22 + 11*C
  | k+1, C => √(4 * (2 + derivConst k C))

theorem derivConst_pos (k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < derivConst k C := by
  induction k with
  | zero => rw [derivConst]; positivity
  | succ k ih => rw [derivConst]; positivity

variable {P M W C D x y : ℝ} {i j : ℕ} {f : ℝ → ℝ}

private theorem base_bound (hP : 0 < P) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hW : 1 ≤ W) (hWM : W ≤ M)
    (hD : 0 < D) (hl : M ≤ P*D) (hu : D*M ≤ 1) :
    (2 + C*D^2*P) * (11 / D) ≤ derivConst 0 C * P / W := by
  have hw : 0 < W := by linarith
  have hm : 0 < M := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (mul_nonneg (derivConst_pos 0 hC).le hP.le) hw hWM)
  rw [derivConst]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ C*P*D by positivity)]

private theorem reverse_bound {S B : ℝ} (hP : 0 < P) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hW : 1 ≤ W) (hWM : W^2 ≤ M) (_hS : 0 ≤ S)
    (h : S^2 ≤ 4*P*(P/⌊M⌋₊ + B*P/W^2)) :
    S ≤ √(4*(2+B))*P/W := by
  have hw : 0 < W := by linarith
  have hm : (1:ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast ((Nat.le_floor_iff (by linarith : 0 ≤ M)).mpr (by simpa using hM) : 1 ≤ ⌊M⌋₊)
  have h₀ : 0 < (⌊M⌋₊ : ℝ) := by linarith
  have hk : P / ⌊M⌋₊ ≤ 2*P/W^2 := by
    rw [div_le_div_iff₀ h₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show W^2 ≤ 2 * ⌊M⌋₊ by linarith [Nat.lt_floor_add_one M]) hP.le]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, sq_sqrt (by positivity)]
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hk le_rfl)
    (by positivity)).trans_eq (by ring))

private theorem card_bound (hl : x ≤ i) (hu : (j:ℝ) ≤ y) (hxy : y-x ≤ P)
    (hP : 0 ≤ P) : ((Ico i j).card:ℝ) ≤ P := by
  rw [Nat.card_Ico]
  rcases le_total i j with hij | hij
  · rw [Nat.cast_sub hij]
    linarith
  · rwa [Nat.sub_eq_zero_of_le hij, Nat.cast_zero]


theorem higher_derivative (k : ℕ) (hM : 1 ≤ M) (hP : M ≤ P) (hC : 0 ≤ C)
    (hW : 1 ≤ W) (hWM : W^(2^k) ≤ M)
    (hD : 0 < D) (hl : M ≤ P*D) (hu : D*M^(k+1) ≤ 1)
    (hi : x ≤ i) (hj : (j:ℝ) ≤ y) (hxy : y-x ≤ P)
    (hf : DB (k+2) f x y (D^2) (C*D^2)) :
    ‖∑ n ∈ Ico i j, phase (f n)‖ ≤ derivConst k C * P / W := by
  have hp : 0 < P := by linarith
  have hm : 0 < M := by linarith
  have hw : 0 < W := by linarith
  induction k generalizing W D y j f with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero] at hWM hu
    have hD₁ : D ≤ 1 := (le_mul_of_one_le_right hD.le hM).trans hu
    have ho := hf.rise hi hj (sq_nonneg _) (by positivity)
    have hr : Rise (Ico i j) (inc (fun n => f n)) (D^2) (C*D^2*P) := by
      exact ⟨ho.lower,fun p hp q hq hpq => (ho.upper _ hp _ hq hpq).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (by positivity)))⟩
    have ha : Amp (Ico i j) (fun _ => 1) 1 0 := ⟨by simp,by simp⟩
    have h₀ := second_simple hD hD₁ (by positivity) zero_le_one le_rfl ha hr (card_bound hi hj hxy hp.le)
    simp only [one_mul,mul_one,mul_zero,zero_mul,add_zero] at h₀
    exact h₀.trans (base_bound hp hM hC hW hWM hD hl hu)
  | succ k ih =>
    have hK : 1 ≤ ⌊M⌋₊ := (Nat.le_floor_iff hm.le).mpr (by simpa using hM)
    have hK' := (Nat.floor_le hm.le).trans hP
    have hWM' : (W^2)^(2^k) ≤ M := by
      rw [← pow_mul, mul_comm 2, ← pow_succ]
      exact hWM
    have hW' : 1 ≤ W^2 := one_le_pow₀ hW
    have h₂ : W^2 ≤ M := (le_self_pow₀ hW' (by positivity : (2:ℕ)^k ≠ 0)).trans hWM'
    rw [derivConst]
    have hB := derivConst_pos k hC
    refine reverse_bound hp hM hB.le hW h₂ (norm_nonneg _) ?_
    refine shift_phase i j (fun n => f n) hK (card_bound hi hj hxy hp.le) hK'
      (by positivity) ?_
    intro h hh
    by_cases hsmall : h ≤ j
    · obtain ⟨hh₁,hh₂⟩ := mem_Ico.mp hh
      have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh₁
      have h₂' : (h:ℝ) ≤ M := (Nat.cast_le.mpr hh₂.le).trans (Nat.floor_le hm.le)
      have hs : 1 ≤ √(h:ℝ) := one_le_sqrt.mpr h₁
      have hl' : M ≤ P * (D * √(h:ℝ)) := hl.trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hD.le hs) hp.le)
      have hu' : (D * √(h:ℝ)) * M^(k+1) ≤ 1 := by
        have hsq : √(h:ℝ) ≤ M := by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) h)]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD.le)
          (by positivity)).trans ?_
        rw [mul_assoc, ← pow_succ']
        exact hu
      have hj' : ((j-h:ℕ):ℝ) ≤ y - h := by rw [Nat.cast_sub hsmall]; linarith
      have hhf := hf.diff h (Nat.cast_nonneg _)
      rw [mul_assoc C] at hhf
      have hd' : (D * √(h:ℝ))^2 = D^2*h := by rw [mul_pow,sq_sqrt (by positivity)]
      rw [← hd'] at hhf
      simpa only [Nat.cast_add] using ih hW' hWM' (mul_pos hD (by linarith)) hl' hu' hj'
        (by linarith : y-(h:ℝ)-x ≤ P) hhf (by positivity)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsmall), Ico_eq_empty_of_le (Nat.zero_le _),
        sum_empty, norm_zero]
      positivity

end Erdos470.Elementary
end
