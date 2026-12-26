module

public import Weird470.FejerKernel

/-!
# Sampling a periodic function on a short arithmetic progression

The mean is the zero Fourier coefficient. Positive and negative
off-diagonal Fejér frequencies use the same real geometric sum bound.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {N : ℕ} [NeZero N] {X K ℓ n h l j : ℕ} {P : ZMod N → ℂ} {V : ℝ}

def geom (ℓ : ℕ) (θ : ℝ) : ℝ := ‖∑ t ∈ range ℓ, phase ((t:ℝ)*θ)‖

theorem geom_nonneg (ℓ : ℕ) (θ : ℝ) : 0 ≤ geom ℓ θ := norm_nonneg _

private lemma sign_char {j : ℕ} {k : ZMod N} (hs : k = (j:ZMod N) ∨ k = -(j:ZMod N)) :
    ‖ZMod.stdAddChar k - 1‖ = ‖phase ((j:ℝ)/N) - 1‖ ∧
    ‖∑ t ∈ range ℓ, ZMod.stdAddChar (k*((t:ZMod N)*(n:ZMod N)))‖ =
      geom ℓ ((j:ℝ)*n/N) := by
  have he : ∑ t ∈ range ℓ, ZMod.stdAddChar ((j:ZMod N)*((t:ZMod N)*(n:ZMod N))) =
      ∑ t ∈ range ℓ, phase ((t:ℝ)*((j:ℝ)*n/N)) := by
    refine sum_congr rfl fun t _ => ?_
    rw [← Nat.cast_mul, ← Nat.cast_mul, stdAddChar_nat]
    push_cast
    congr 1
    ring
  rcases hs with rfl|rfl
  · rw [stdAddChar_nat, he]; exact ⟨rfl,rfl⟩
  · simp only [neg_mul, ← conj_stdAddChar, ← map_sum, he, stdAddChar_nat,
      Complex.norm_conj, geom]
    simpa using Complex.norm_conj (phase ((j:ℝ)/N) - 1)

private lemma small_mode {k : ZMod N} (hs : k = (j:ZMod N) ∨ k = -(j:ZMod N))
    (hj : 1 ≤ j) (hk : 2*j ≤ N) (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, ZMod.stdAddChar (k*((t:ZMod N)*(n:ZMod N))) * hat P k‖ ≤
      (N:ℝ)*V/2 * ((j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  obtain ⟨he,he'⟩ := sign_char (n := n) (ℓ := ℓ) hs
  have hθ : |(j:ℝ)/N| ≤ 1/2 := by
    rw [abs_of_pos (by positivity : 0 < (j:ℝ)/N), div_le_iff₀ hn]
    linarith [show 2*(j:ℝ) ≤ N by exact_mod_cast hk]
  have hlo : 2*((j:ℝ)/N) ≤ ‖ZMod.stdAddChar k - 1‖ := by
    rw [he]
    apply le_trans _ (le_norm_phase_sub_one hθ)
    rw [abs_of_pos (by positivity : 0 < (j:ℝ)/N)]
    gcongr
    norm_num
  have hhi : ∑ t : ZMod N, ‖diff P t‖ ≤ (N:ℝ)*V := by
    simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
      sum_le_card_nsmul univ (fun t => ‖diff P t‖) V (fun t _ => hd t)
  have hb := (mul_le_mul_of_nonneg_right hlo (norm_nonneg (hat P k))).trans
    ((variation_bound P k).trans (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn.le)))
  rw [inv_mul_cancel_left₀ hn.ne'] at hb
  have hm : ‖hat P k‖ ≤ (N:ℝ)*V/2 * (j:ℝ)⁻¹ := by
    field_simp at hb ⊢
    linarith
  rw [← sum_mul, norm_mul, he', mul_comm, ← mul_assoc ((N:ℝ)*V/2)]
  exact mul_le_mul_of_nonneg_right hm (geom_nonneg _ _)

private lemma diff_sums {G : ℕ → ℝ} (hG : ∀ j, 0 ≤ G j) (hz : G 0 = 0) (hh : h < K) :
    (∑ l ∈ range K, (G (h-l) + G (l-h))) ≤ 2 * ∑ j ∈ Icc 1 K, G j := by
  have hp : ∑ j ∈ insert 0 (Icc 1 K), G j = ∑ j ∈ Icc 1 K, G j := by
    rw [sum_insert (by simp), hz, zero_add]
  rw [sum_add_distrib, two_mul, ← hp]
  apply add_le_add
  · rw [← sum_filter_of_ne (p := fun l => l < h)]
    · exact sum_injective_nat (fun l => h-l)
        (fun l hl => by simp only [mem_filter, mem_range] at hl
                        rw [mem_insert, mem_Icc]; omega)
        (fun l hl m hm he => by simp only [mem_coe, mem_filter] at hl hm; dsimp at he; omega)
        (fun j _ => hG j)
    · intro l _ hne
      by_contra! hfalse
      exact hne (by rw [Nat.sub_eq_zero_of_le hfalse, hz])
  · rw [← sum_filter_of_ne (p := fun l => h < l)]
    · exact sum_injective_nat (fun l => l-h)
        (fun l hl => by simp only [mem_filter, mem_range] at hl
                        rw [mem_insert, mem_Icc]; omega)
        (fun l hl m hm he => by simp only [mem_coe, mem_filter] at hl hm; dsimp at he; omega)
        (fun j _ => hG j)
    · intro l _ hne
      by_contra! hfalse
      exact hne (by rw [Nat.sub_eq_zero_of_le hfalse, hz])



private def fejerEntry (P : ZMod N → ℂ) (h l : ℕ) (x : ZMod N) : ℂ :=
  ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*x) * hat P ((h:ZMod N)-(l:ZMod N))
    - if h = l then hat P 0 else 0

private lemma offdiag_eq (hK : 1 ≤ K) (P : ZMod N → ℂ) (x : ZMod N) :
    fejerPoly K P x - hat P 0 =
      (K:ℂ)⁻¹ * ∑ h ∈ range K, ∑ l ∈ range K, fejerEntry P h l x := by
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have he : ∑ h ∈ range K, ∑ l ∈ range K, (if h = l then hat P 0 else 0) =
      (K:ℂ)*hat P 0 := by
    simp [sum_ite_eq, sum_ite_of_true]
  simp only [fejerPoly, fejerEntry, sum_sub_distrib, he, mul_sub, inv_mul_cancel_left₀ hk]

private lemma fejer_pair (hh : h < K) (hl : l < K) (hKN : 2*K ≤ N)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, fejerEntry P h l ((t:ZMod N)*(n:ZMod N))‖ ≤
      (N:ℝ)*V/2 * (((h-l:ℕ):ℝ)⁻¹ * geom ℓ (((h-l:ℕ):ℝ)*n/N) +
                    ((l-h:ℕ):ℝ)⁻¹ * geom ℓ (((l-h:ℕ):ℝ)*n/N)) := by
  rcases lt_trichotomy l h with hlt|rfl|hgt
  · simp only [fejerEntry, ite_eq_right (ne_of_gt hlt), sub_zero, Nat.sub_eq_zero_of_le hlt.le,
      Nat.cast_zero, inv_zero, zero_mul, add_zero]
    exact small_mode (j := h-l) (.inl (Nat.cast_sub hlt.le).symm) (by omega) (by omega) hd ℓ n
  · simp [fejerEntry, AddChar.map_zero_eq_one]
  · simp only [fejerEntry, ite_eq_right (ne_of_lt hgt), sub_zero, Nat.sub_eq_zero_of_le hgt.le,
      Nat.cast_zero, inv_zero, zero_mul, zero_add]
    exact small_mode (j := l-h) (.inr (by rw [Nat.cast_sub hgt.le, neg_sub]))
      (by omega) (by omega) hd ℓ n

private lemma fejer_progression (hK : 1 ≤ K) (hKN : 2*K ≤ N)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, (fejerPoly K P ((t:ZMod N)*(n:ZMod N)) - hat P 0)‖ ≤
      N*V * ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N) := by
  let G (j : ℕ) := (j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N)
  have hG (j : ℕ) : 0 ≤ G j := mul_nonneg (by positivity) (geom_nonneg _ _)
  have hz : G 0 = 0 := by simp [G]
  have hV : 0 ≤ V := (norm_nonneg _).trans (hd 0)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  simp only [offdiag_eq hK, ← mul_sum]
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hk, sum_comm]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  refine le_trans (sum_le_card_nsmul _ _ (N*V * ∑ j ∈ Icc 1 K, G j) ?_) ?_
  case refine_2 => rw [card_range]
  intro h hh
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (fun l hl =>
    fejer_pair (mem_range.mp hh) (mem_range.mp hl) hKN hd ℓ n))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (diff_sums hG hz (mem_range.mp hh))
    (by positivity : 0 ≤ (N:ℝ)*V/2)).trans_eq (by unfold G; ring)

theorem progression_mean (hK : 1 ≤ K) (hKN : 2*K ≤ N) (hn : N ≤ 2*X+2)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, (P ((t:ZMod N)*(n:ZMod N)) - hat P 0)‖ ≤
      N*V * ((ℓ:ℝ)*logScale X/K + ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N)) := by
  have he (x : ZMod N) : P x - hat P 0 =
      (P x - fejerPoly K P x) + (fejerPoly K P x - hat P 0) := by ring
  simp only [he, sum_add_distrib]
  rw [mul_add]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (fejer_progression hK hKN hd ℓ n)
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul (range ℓ) _ _ (fun t _ =>
    fejer_error hK (by omega : K ≤ N) hn hd ((t:ZMod N)*(n:ZMod N))))
  rw [card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)


end PrimeReduction.Lattice
end
