module

public import Weird470.ProdPeak
public import Weird470.HUpper

/-!
# The peak polynomial against the upper sieve

Each off-diagonal term is the same sieve transform evaluated at a
nonzero integer multiple of the original frequency.
-/

@[expose] public section

open Finset Filter Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {X q K i j z R : ℕ} {a b t u B ε : ℝ} {ξ : ℕ → ℂ} {c : ℕ → ℝ}

private theorem peak_phase_pow (x : ℝ) (m : ℕ) :
    (phase x)^m = phase ((m:ℝ) * x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,← phase_add,Nat.cast_succ,add_mul,one_mul]

private theorem peak_correlation (X : ℕ) (a b : ℝ) (R : ℕ) (c : ℕ → ℝ)
    (ξ : ℕ → ℂ) (u : ℝ) (i j : ℕ) :
    (∑ n ∈ band X a b, ((divisorSum R c n / (n:ℝ):ℝ):ℂ) *
      ((ξ n * phase (u * log (n:ℝ)))^i * conj ((ξ n * phase (u * log (n:ℝ)))^j))) =
      sieveSum ((X:ℝ)^a) ((X:ℝ)^b) R c
        (fun n => ξ n^i * conj (ξ n^j)) (((i:ℝ)-j)*u) := by
  rw [band_eq_block,sieveSum]
  apply sum_congr rfl
  intro n _
  rw [signal,show ((i:ℝ)-j)*u * log (n:ℝ) =
    i*(u*log (n:ℝ))-j*(u*log (n:ℝ)) by ring, phase_sub,
    mul_pow,mul_pow,peak_phase_pow,peak_phase_pow,map_mul]
  push_cast
  ring

private theorem peak_frequency (hX : K ≤ X) (hi : i ∈ range K) (hj : j ∈ range K)
    (hij : i ≠ j) (C : ℝ) (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C) :
    t ≤ |((i:ℝ)-j)*u| ∧ |((i:ℝ)-j)*u| ≤ (X:ℝ)^(C+1) := by
  rw [mem_range] at hi hj
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hgap : 1 ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [neg_le_abs ((i:ℝ)-j)]
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i:ℝ)-j)]
  have hlim : |(i:ℝ)-j| ≤ X := by
    have hi' : (i:ℝ) ≤ X := by exact_mod_cast (show i ≤ X by omega)
    have hj' : (j:ℝ) ≤ X := by exact_mod_cast (show j ≤ X by omega)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],
      by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩
  rw [abs_mul,Real.rpow_add hx,Real.rpow_one,mul_comm ((X:ℝ)^C)]
  exact ⟨ht.trans (le_mul_of_one_le_left (abs_nonneg _) hgap),
    mul_le_mul hlim hu (abs_nonneg _) hx.le⟩

theorem peak_sieve (hK : 0 < K) (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B)
    (C : ℝ) (hq : 0 < q) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ z R : ℕ, ∀ c : ℕ → ℝ,
      HarmonicUpper X z a B R c → ∀ ξ : ℕ → ℂ, Twist q ξ →
      ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      (∑ n ∈ band X a b, divisorSum R c n / (n:ℝ) *
        peak K (ξ n * phase (u * log (n:ℝ)))) ≤
      (∑ n ∈ band X a b, divisorSum R c n / (n:ℝ)) / K + ε := by
  filter_upwards [sieve_cancel ha (ha.le.trans hab) hB (C+1) hq ht he,
    eventually_ge_atTop K] with X h hX
  intro z R c hc ξ hξ u hut hu
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hK.trans_le hX
  apply peak_sum_upper _ _ _ hK he.le
  · exact fun n _ => div_nonneg (hc.nonneg n) (by positivity)
  · intro n _
    rw [norm_mul,norm_phase,mul_one]
    exact hξ.bound n
  intro i hi j hj hij
  rw [peak_correlation]
  have hfreq := peak_frequency hX hi hj hij C hut hu
  exact h _ _ le_rfl (Real.rpow_le_rpow_of_exponent_le hx hab) le_rfl
    R hc.level c hc.bound hc.nonneg hc.mass hc.mean _
    ((hξ.pow i).mul (hξ.pow j).adjoint) _ hfreq.1 hfreq.2

private theorem peak_prime_weight (hX : 1 < (X:ℝ)) (ha : 0 < a) (hb : b ≤ 2*a)
    (hc : HarmonicUpper X ⌊(X:ℝ)^a⌋₊ a B R c) {p : ℕ}
    (hp : p ∈ band X a b) (hp' : p.Prime) :
    log (p:ℝ) / log (X:ℝ) / p ≤ 2 * a * (divisorSum R c p / p) := by
  have hrough : Rough ⌊(X:ℝ)^a⌋₊ p := by
    intro r hr hle hd
    have h := (Nat.prime_dvd_prime_iff_eq hr hp').mp hd
    exact (mem_Ioc.mp hp).1.not_ge (h ▸ hle)
  have h₁ : 1 ≤ divisorSum R c p := by
    have h := hc.upper p
    rwa [rho,ite_eq_left hrough] at h
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp'.pos
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hsize : (p:ℝ) ≤ (X:ℝ)^b := (Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans
    (Nat.floor_le (by positivity))
  have hlog := Real.log_le_log hp₀ hsize
  rw [Real.log_rpow hx₀] at hlog
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((((div_le_iff₀ (Real.log_pos hX)).mpr hlog).trans hb).trans
    (le_mul_of_one_le_right (by positivity) h₁)) hp₀.le

private theorem peak_mass_arithmetic {K : ℕ} {M r η ε : ℝ}
    (hK : 0 < K) (hK' : 4*M ≤ (K:ℝ)) (hr : 0 ≤ r)
    (ha : 0 < a) (he : 0 < ε) (hη : η = ε/(8*a)) :
    2*a * ((M/a * r + η)/K + η) ≤ r/2 + ε/2 := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk₀ : 0 < (K:ℝ) := by linarith
  have hη' : 0 ≤ η := by rw [hη]; positivity
  have h₁ : 2*a * (M/a * r / K) ≤ r/2 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hK' hr]
  have h₂ := mul_le_mul_of_nonneg_left (div_le_self hη' hk)
    (show 0 ≤ 2*a by positivity)
  have h₃ : 4*a*η = ε/2 := by rw [hη]; field_simp; norm_num
  rw [add_div]
  linarith

theorem peak_prime_upper {M : ℝ} (hK : 0 < K) (hK' : 4*M ≤ (K:ℝ))
    (hM : 1 ≤ M) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) (C : ℝ)
    (hq : 0 < q) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, ∀ c : ℕ → ℝ,
      HarmonicUpper X ⌊(X:ℝ)^a⌋₊ a (M/a) R c → ∀ ξ : ℕ → ℂ, Twist q ξ →
      ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      (∑ p ∈ band X a b with p.Prime, log (p:ℝ) / log (X:ℝ) / p *
        peak K (ξ p * phase (u * log (p:ℝ)))) ≤ (b-a)/2 + ε/2 := by
  let η := ε / (8*a)
  have hη : 0 < η := by unfold η; positivity
  have hB : 0 ≤ M/a := div_nonneg (by linarith) ha.le
  filter_upwards [peak_sieve hK ha hab hB C hq ht hη,
    harmonic_upper_mass ha hab hB,neg_power_eventually (show 0 < a/3 by positivity) hη,
    eventually_ge_atTop 2] with X hs hm hn hX
  intro R c hc ξ hξ u hut hu
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hm' := (hm _ R c hc).trans (add_le_add le_rfl hn)
  have hsum := (hs _ R c hc ξ hξ u hut hu).trans
    (add_le_add (div_le_div_of_nonneg_right hm' (by positivity)) le_rfl)
  apply le_trans _ (peak_mass_arithmetic hK hK' (sub_nonneg.mpr hab) ha he (rfl : η = _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime _)
    (fun n _ _ => mul_nonneg (by positivity) (mul_nonneg
      (div_nonneg (hc.nonneg _) (by positivity)) (peak_nonneg _ _))))
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (peak_prime_weight hx ha hb hc (mem_filter.mp hp).1 (mem_filter.mp hp).2)
    (peak_nonneg _ _)

end Erdos470.Elementary
end
