module

public import Weird470.HLog
public import Weird470.DftEnergy

/-!
# Uniform periodic multipliers
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

/-- A q-periodic complex multiplier bounded by one. -/
structure Twist (q : ℕ) (ξ : ℕ → ℂ) : Prop where
  bound : ∀ i, ‖ξ i‖ ≤ 1
  congr : ∀ i j, i % q = j % q → ξ i = ξ j

namespace Twist
variable {q : ℕ} {ξ ζ : ℕ → ℂ}

theorem const {z : ℂ} (hz : ‖z‖ ≤ 1) (q : ℕ) : Twist q (fun _ => z) :=
  ⟨fun _ => hz,fun _ _ _ => rfl⟩

theorem one (q : ℕ) : Twist q (fun _ => 1) := const (by simp) q

theorem mul (h : Twist q ξ) (h' : Twist q ζ) : Twist q (fun i => ξ i * ζ i) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.bound i)).trans (h'.bound i)
  · rw [h.congr i j hij,h'.congr i j hij]

theorem scale (h : Twist q ξ) (m : ℕ) : Twist q (fun i => ξ (m*i)) := by
  refine ⟨fun i => h.bound _,fun i j hij => h.congr _ _ ?_⟩
  rw [Nat.mul_mod, Nat.mul_mod m j, hij]

theorem pow (h : Twist q ξ) (k : ℕ) : Twist q (fun i => ξ i ^ k) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h.bound i)
  · rw [h.congr i j hij]

theorem adjoint (h : Twist q ξ) : Twist q (fun i => conj (ξ i)) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [Complex.norm_conj]; exact h.bound i
  · rw [h.congr i j hij]

theorem of_mod (h : Twist q ξ) (i : ℕ) : ξ (i % q) = ξ i :=
  h.congr _ _ (Nat.mod_mod _ _)

theorem modq (h : Twist q ξ) (i : ℕ) : ξ (i + q) = ξ i :=
  h.congr _ _ (Nat.add_mod_right _ _)

theorem residue_indicator (q r : ℕ) :
    Twist q (fun n => if n % q = r then 1 else 0) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · split <;> simp
  · rw [hij]

theorem additive [NeZero q] (h : Twist q ξ) :
    ∃ H : ZMod q → ℂ, (∀ r, ‖H r‖ ≤ 1) ∧ ∀ n : ℕ,
      ξ n = ∑ r : ZMod q, H r * phase (((r.val:ℝ)/q) * n) := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  let f := fun r : ZMod q => ξ r.val
  refine ⟨hat f,fun r => ?_,fun n => ?_⟩
  · have hp : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    refine (norm_hat_le f r).trans ?_
    have hs := sum_le_card_nsmul univ (fun a : ZMod q => ‖f a‖) 1 (fun a _ => h.bound _)
    rw [card_univ, ZMod.card,nsmul_eq_mul,mul_one] at hs
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans_eq
      (inv_mul_cancel₀ hp)
  · have he : ξ n = f (n:ZMod q) := by simp [f,ZMod.val_natCast,h.of_mod]
    rw [he, inversion f (n:ZMod q)]
    refine sum_congr rfl (fun r _ => ?_)
    have hr : ZMod.stdAddChar (r*(n:ZMod q)) = phase (((r.val:ℝ)/q) * n) := by
      rw [show r*(n:ZMod q) = ((r.val*n:ℕ):ZMod q) by
        rw [Nat.cast_mul,ZMod.natCast_zmod_val], stdAddChar_nat, Nat.cast_mul]
      congr 1
      ring
    rw [hr,mul_comm]

end Twist


theorem LogSaved.twist {X q : ℕ} {N v κ : ℝ} (h : LogSaved X N v κ)
    (hq : 0 < q) {ξ : ℕ → ℂ} (hξ : Twist q ξ)
    {i j : ℕ} (hi : N ≤ i) (hj : (j:ℝ) ≤ 3*N) :
    ‖∑ n ∈ Ico i j, ξ n * phase (v * log (n:ℝ))‖ ≤ q * (N / (X:ℝ)^κ) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨H,hH,hF⟩ := hξ.additive
  have he : (∑ n ∈ Ico i j, ξ n * phase (v * log (n:ℝ))) =
      ∑ r : ZMod q, H r *
        ∑ n ∈ Ico i j, phase (v * log (n:ℝ) + ((r.val:ℝ)/q) * n) := by
    simp only [hF, sum_mul, mul_sum, phase_add]
    rw [sum_comm]
    exact sum_congr rfl (fun r _ => sum_congr rfl (fun n _ => by ring))
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul, card_univ, ZMod.card] using sum_le_card_nsmul univ
    (fun r : ZMod q => ‖H r *
      ∑ n ∈ Ico i j, phase (v * log (n:ℝ) + ((r.val:ℝ)/q) * n)‖)
    (N/(X:ℝ)^κ) (fun r _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hH _)).trans (h _ _ hi hj _))

end Erdos470.Elementary
end
