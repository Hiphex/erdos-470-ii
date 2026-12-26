module

public import Weird470.SmoothRange
public import Weird470.ProdNeutral

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}


variable {a₀ : ℤ}

lemma rational_short (h : ShortWindow X H u v e) (p : ℤ) (q : ℕ) (β : ℝ) :
    let α := (p:ℝ)/(2*q*X)
    let f := short X H u v ((p:ℝ)/q) β
    pairing (Ioc u v) (primeError X) (quadratic X α β) / (H:ℂ) =
      against X f - total X f := by
  dsimp only
  rw [short_discrepancy h,pairing,Finset.sum_div]
  apply sum_congr rfl
  intro n _
  have hp : (primeError X n:ℂ) / H = primeDiff X H n := by
    unfold primeError primeDiff
    split <;> simp
  rw [← hp,div_mul_eq_mul_div]
  unfold quadratic shortPhase
  congr 4
  ring

lemma rational_shift (h : SmoothingRange X H A B e)
    {i j : ℕ} (hj : j ∈ range (A+1))
    (α β : ℝ) :
    let z : ℝ := 3*H+i-j
    ‖pairing (shifted X H i) (primeError X) (fun n => quadratic (X-3*H) α β (n+i-j))‖ =
      ‖pairing (shifted X H i) (primeError X) (quadratic X α (β+2*α*z))‖ := by
  let z : ℝ := 3*H+i-j
  have hr := h.room
  have ha := h.scale.width
  rw [mem_range] at hj
  have hc : pairing (shifted X H i) (primeError X) (fun n => quadratic (X-3*H) α β (n+i-j)) =
      phase (α*z^2+β*z) * pairing (shifted X H i) (primeError X)
        (quadratic X α (β+2*α*z)) := by
    unfold pairing
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    simp only [shifted,mem_filter,centers,mem_Icc] at hn
    have hu : j ≤ n+i := by omega
    have hph : quadratic (X-3*H) α β (n+i-j) =
        phase (α*z^2+β*z) * quadratic X α (β+2*α*z) n := by
      unfold quadratic
      rw [← phase_add,Nat.cast_sub hu,Nat.cast_add,Nat.cast_sub h.scale.large,Nat.cast_mul,
        Nat.cast_ofNat]
      congr 1
      unfold z
      ring
    dsimp only
    rw [hph]
    ring
  rw [hc,norm_mul,norm_phase,one_mul]

lemma rational_beta (h : SmoothingRange X H A B e)
    {i j : ℕ} (hi : i ∈ range (A+1)) (hj : j ∈ range (A+1))
    (hq : 1 ≤ q) (hp : a₀.natAbs ≤ U) (hb : |β| ≤ (U:ℝ)*(↑(3*H):ℝ)/X) :
    |β+2*((a₀:ℝ)/(2*q*X))*(3*H+i-j)| ≤ 10*(U:ℝ)*H/X := by
  have hX := h.scale.pos
  have ha := h.scale.width
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp' : |(a₀:ℝ)| ≤ U := by
    have ht := Int.ofNat_le.mpr hp
    rw [Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hi' : (i:ℝ) ≤ H := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi)).trans ha
  have hj' : (j:ℝ) ≤ H := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hj)).trans ha
  have hz : |3*(H:ℝ)+i-j| ≤ 4*H := by
    have hi0 : 0 ≤ (i:ℝ) := by positivity
    have hj0 : 0 ≤ (j:ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : |2*((a₀:ℝ)/(2*q*X))| ≤ (U:ℝ)/X := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : (0:ℝ)<2*(q:ℝ)*X)]
    calc
      _ ≤ 2*((U:ℝ)/(2*1*X)) := by gcongr
      _ = _ := by ring
  push_cast at hb
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hb (mul_le_mul ht hz (abs_nonneg _) (by positivity))).trans (by
    rw [div_mul_eq_mul_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [show 0 ≤ (U:ℝ)*H by positivity])

lemma one_short_pair (ht : TestPrimes) (he : 0 < e) (he' : e ≤ 0.001)
    (hU : 1 ≤ U) (p : ℤ) (hq : 1 ≤ q) :
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v (e/2) →
      |β| ≤ 10*U*H/X →
      ‖pairing (Ioc u v) (primeError X) (quadratic X ((p:ℝ)/(2*q*X)) β)‖ ≤ (H:ℝ)/U := by
  have hU' : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have he₂ : e/2 ≤ 0.001 := by linarith
  have h₁ := ht (half_pos he) he₂ (by linarith : 1 ≤ 10*(U:ℝ))
    (show (0:ℝ)<1/U by positivity) p q hq
  filter_upwards [h₁,eventually_shortWindow (half_pos he) he₂,ev_grid] with X ht hw g
  intro H u v β h hb
  have hm := ht H u v β h hb
  dsimp only at hm
  rw [← rational_short (hw H u v h) p q β,norm_div,Complex.norm_natCast,
    div_le_iff₀ (g.width h)] at hm
  exact hm.trans_eq (by ring)

theorem smooth_waves (ht : TestPrimes) (he : 0 < e) (he' : e ≤ 0.001)
    (hU : 1 ≤ U) :
    ∀ᶠ X : ℕ in atTop, ∀ H A B, SmoothingRange X H A B e →
      RationalWaves X (3*H) U (smooth X H A B) := by
  have ht' : ∀ᶠ X : ℕ in atTop, ∀ q ∈ Icc 1 U, ∀ p ∈ Icc (-(U:ℤ)) U,
      ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v (e/2) →
      |β| ≤ 10*U*H/X →
      ‖pairing (Ioc u v) (primeError X) (quadratic X ((p:ℝ)/(2*q*X)) β)‖ ≤ (H:ℝ)/U :=
    (eventually_all_finset _).mpr (fun q hq => (eventually_all_finset _).mpr
      (fun p _ => one_short_pair ht he he' hU p (mem_Icc.mp hq).1))
  filter_upwards [ht'] with X hw
  intro H A B h q hq hqu p hp β hb
  change ‖pairing (outer X H) (test X H A (triangle B))
    (quadratic (X-3*H) ((p:ℝ)/(2*q*X)) β)‖ ≤ _
  apply test_pair_bound h.kernel h.scale
  intro i hi j hj
  rw [rational_shift h hj]
  obtain ⟨h₁,h₂⟩ := h.shift hi
  rw [h₂]
  have hp' : p ∈ Icc (-(U:ℤ)) U := mem_Icc.mpr (by omega)
  refine (hw q (mem_Icc.mpr ⟨hq,hqu⟩) p hp' H _ _ _ h₁ (rational_beta h hi hj hq hp hb)).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)


end Transfer
end Erdos470.Elementary
end
