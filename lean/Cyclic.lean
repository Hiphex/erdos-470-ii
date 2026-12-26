import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fourier conventions for the finite prime estimates

The real argument of phase counts turns. The normalized forward transform
has a negative sign and uses counting measure divided by the group order.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

def phase (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

private lemma phase_eq (t : ℝ) :
    phase t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ):ℂ)) := by
  unfold phase
  congr 1
  push_cast
  ring

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase_eq, Complex.norm_exp_I_mul_ofReal]

theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  rw [phase_eq, phase_eq, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul,
    Complex.ofReal_neg]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem norm_phase_sub_one (t : ℝ) : ‖phase t - 1‖ = 2 * |Real.sin (Real.pi*t)| := by
  rw [phase_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*Real.pi*t/2 = Real.pi*t by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem norm_phase_sub_one_le (t : ℝ) : ‖phase t-1‖ ≤ 2*Real.pi*|t| := by
  rw [norm_phase_sub_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos Real.pi_pos])

theorem le_norm_phase_sub_one {t : ℝ} (ht : |t| ≤ 1/2) :
    4*|t| ≤ ‖phase t-1‖ := by
  have hp := Real.pi_pos
  have h : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  rw [norm_phase_sub_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h)
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [abs_mul, abs_of_pos hp]
  exact le_of_eq (by field_simp; ring)

variable {N : ℕ} [NeZero N]

theorem stdAddChar_int (N : ℕ) [NeZero N] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod N) = phase ((j:ℝ)/N) := by
  rw [ZMod.stdAddChar_coe, phase]
  push_cast
  rw [mul_div_assoc]

theorem stdAddChar_nat (N : ℕ) [NeZero N] (j : ℕ) :
    ZMod.stdAddChar (j : ZMod N) = phase ((j:ℝ)/N) := by
  simpa using stdAddChar_int N (j:ℤ)

@[simp] theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 :=
  AddChar.norm_apply _ _

theorem conj_stdAddChar (x : ZMod N) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
  (AddChar.map_neg_eq_conj _ _).symm

/-- Forward transform with a factor 1/N and a negative sign. -/
def hat (f : ZMod N → ℂ) (k : ZMod N) : ℂ := (N:ℂ)⁻¹ * ZMod.dft f k

theorem hat_apply (f : ZMod N → ℂ) (k : ZMod N) :
    hat f k = (N:ℂ)⁻¹ * ∑ t : ZMod N, ZMod.stdAddChar (-(t*k)) * f t := rfl

#print axioms phase_neg
#print axioms stdAddChar_int
#print axioms le_norm_phase_sub_one
#print axioms norm_phase_sub_one_le

end PrimeReduction.Cyclic
end
