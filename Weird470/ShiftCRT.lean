module

public import Weird470.ShiftDensity

/-!
# Common residue classes for two translated divisor conditions

Each compatible pair d,e gives exactly one residue modulo lcm(d,e).
The residue choice is explicit and works also for noncoprime moduli.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary

variable {R u d e a m i j : ℕ} {p : ℕ × ℕ} {c : ℕ → ℝ} {C : ℝ}

/-- The first nonnegative offset t with m+t congruent to i modulo u. -/
def residueOffset (u m i : ℕ) := (i + (u-1)*m) % u

theorem residueOffset_lt (hu : 1 ≤ u) (m i : ℕ) : residueOffset u m i < u :=
  Nat.mod_lt _ hu

theorem residueOffset_spec (hu : 1 ≤ u) (m i : ℕ) :
    m + residueOffset u m i ≡ i [MOD u] := by
  apply ((Nat.mod_modEq _ _).add_left m).trans
  have he : m + (i + (u-1)*m) = i + u*m := by
    rw [← show u-1+1 = u by omega] -- avoid subtraction in the modular equality
    simp
    ring
  rw [he]
  exact Nat.add_mul_mod_self_left _ _ _

theorem modEq_lcm : i ≡ j [MOD d.lcm e] ↔ i ≡ j [MOD d] ∧ i ≡ j [MOD e] := by
  constructor
  · intro h
    exact ⟨h.of_dvd (Nat.dvd_lcm_left _ _),h.of_dvd (Nat.dvd_lcm_right _ _)⟩
  · rintro ⟨hd,he⟩
    rcases le_total i j with h|h
    · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hd) ((Nat.modEq_iff_dvd' h).mp he))
    · exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hd.symm) ((Nat.modEq_iff_dvd' h).mp he.symm))).symm

def compatible (R a : ℕ) := (divisorPairs R).filter (fun p => shiftGcd p ∣ a)

def crtResidue (p : ℕ × ℕ) (a : ℕ) :=
  if h : shiftGcd p ∣ a then residueOffset (shiftPeriod p) a
    (Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr h)).val else 0

theorem crtResidue_spec (hp : p ∈ compatible R a) :
    p.1 ∣ crtResidue p a ∧ p.2 ∣ crtResidue p a + a := by
  obtain ⟨hp,hg⟩ := mem_filter.mp hp
  have hu := (shiftPeriod_bounds hp).1
  let z := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr hg)
  have he : crtResidue p a = residueOffset (shiftPeriod p) a z.val := dite_eq_left hg
  rw [he, Nat.add_comm _ a, ← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  obtain ⟨hd,he'⟩ := modEq_lcm.mp (residueOffset_spec hu a z.val)
  refine ⟨Nat.ModEq.add_left_cancel' a ?_, he'.trans z.property.2⟩
  rw [Nat.add_zero]
  exact hd.trans z.property.1

theorem crtResidue_iff (hp : p ∈ divisorPairs R) (a m : ℕ) :
    p.1 ∣ m ∧ p.2 ∣ m+a ↔
      shiftGcd p ∣ a ∧ m ≡ crtResidue p a [MOD shiftPeriod p] := by
  constructor
  · rintro ⟨hd,he⟩
    have hg : shiftGcd p ∣ a := (Nat.dvd_add_iff_right
      (dvd_trans (Nat.gcd_dvd_left _ _) hd)).mpr (dvd_trans (Nat.gcd_dvd_right _ _) he)
    obtain ⟨hi,hj⟩ := crtResidue_spec (mem_filter.mpr ⟨hp,hg⟩ : p ∈ compatible R a)
    refine ⟨hg,modEq_lcm.mpr ⟨?_,Nat.ModEq.add_right_cancel' a ?_⟩⟩
    · exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hi).symm
    · exact (Nat.modEq_zero_iff_dvd.mpr he).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm
  · rintro ⟨hg,h⟩
    obtain ⟨hi,hj⟩ := crtResidue_spec (mem_filter.mpr ⟨hp,hg⟩ : p ∈ compatible R a)
    obtain ⟨hd,he⟩ := modEq_lcm.mp h
    exact ⟨Nat.modEq_zero_iff_dvd.mp (hd.trans (Nat.modEq_zero_iff_dvd.mpr hi)),
      Nat.modEq_zero_iff_dvd.mp ((he.add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hj))⟩

def resSum (s : Finset ℕ) (u i : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ s with m ≡ i [MOD u], f m

theorem pair_expand (c : ℕ → ℝ) (R m a : ℕ) :
    divisorSum R c m * divisorSum R c (m+a) =
      ∑ p ∈ compatible R a, if m ≡ crtResidue p a [MOD shiftPeriod p]
        then pairCoeff c p else 0 := by
  rw [divisorSum,divisorSum,sum_filter,sum_filter,sum_mul_sum,← sum_product',
    compatible,sum_filter]
  unfold divisorPairs
  refine sum_congr rfl fun p hp => ?_
  have he := crtResidue_iff hp a m
  simp only [pairCoeff,ite_mul,mul_ite,mul_zero,zero_mul,← ite_and,and_comm.trans he]

theorem pair_sum_expand (c : ℕ → ℝ) (R a : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ s, divisorSum R c m * divisorSum R c (m+a) * f m) =
    ∑ p ∈ compatible R a, pairCoeff c p * resSum s (shiftPeriod p) (crtResidue p a) f := by
  simp only [pair_expand,sum_mul,ite_mul,zero_mul,resSum,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]

theorem shiftDensity_compatible (R a : ℕ) (c : ℕ → ℝ) :
    shiftDensity R c a = ∑ p ∈ compatible R a, pairCoeff c p / shiftPeriod p := by
  rw [shiftDensity,compatible,sum_filter]
  rfl

theorem Majorant.compatible_mass (hc : Majorant R c C) (a : ℕ) :
    ∑ p ∈ compatible R a, |pairCoeff c p| ≤ (R:ℝ)^2 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
    hc.pair_mass


end Erdos470.Elementary
end
