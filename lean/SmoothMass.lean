import SmoothRange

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


lemma SmoothingRange.include (h : SmoothingRange X H A B e) (g : Grid X s) :
    outer X H ⊆ sample X := by
  rw [h.toIoc]
  exact g.include h.span (half_pos h.eps).le

lemma SmoothingRange.rescale_sum (h : SmoothingRange X H A B e) (g : Grid X s)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ sample X with P n, rescale H (smooth X H A B) n) =
      ((∑ n ∈ outer X H with P n, smooth X H A B n : ℝ):ℂ) / H := by
  rw [← sum_subset (filter_subset_filter P (h.include g))]
  · simp only [rescale,Complex.ofReal_sum,Finset.sum_div]
  · intro n hn hm
    have hz : smooth X H A B n = 0 := by
      by_contra hk
      exact hm (mem_filter.mpr ⟨h.window.support n hk,(mem_filter.mp hn).2⟩)
    simp [rescale,hz]

lemma SmoothingRange.total (h : SmoothingRange X H A B e) (g : Grid X s) :
    Transfer.total X (rescale H (smooth X H A B)) =
      ((∑ n ∈ outer X H, smooth X H A B n : ℝ):ℂ) / H := by
  simpa only [Transfer.total,Finset.filter_true] using h.rescale_sum g (fun _ => True)

lemma SmoothingRange.loss (h : SmoothingRange X H A B e) (g : Grid X s) (q : ℕ) :
    Transfer.loss X (rescale H (smooth X H A B)) q =
      |(∑ n ∈ outer X H with q ∣ n, smooth X H A B n) -
       (∑ n ∈ outer X H, smooth X H A B n)/q| / H := by
  rw [Transfer.loss,progression,h.rescale_sum g,h.total g,div_right_comm _ (H:ℂ),
    ← sub_div,norm_div,Complex.norm_natCast,← Complex.ofReal_natCast q,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma SmoothingRange.energy (h : SmoothingRange X H A B e) (g : Grid X s) :
    ‖against X (rescale H (smooth X H A B)) - Transfer.total X (rescale H (smooth X H A B))‖ =
      (∑ y ∈ centers X H, (fluct X H A (triangle B) y)^2) / (H:ℝ) := by
  rw [against,h.rescale_sum g,h.total g,← mul_div_assoc,← sub_div,norm_div,Complex.norm_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold smooth
  rw [← variance h.kernel h.scale,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

lemma SmoothingRange.total_bound (h : SmoothingRange X H A B e) (g : Grid X s) (hU : 1 ≤ U)
    (hw : RationalWaves X (3*H) U (smooth X H A B)) :
    ‖Transfer.total X (rescale H (smooth X H A B))‖ ≤ 3/(U:ℝ) := by
  have hb := hw 1 le_rfl hU 0 (by simp) 0 (by rw [abs_zero]; positivity)
  simp only [quadWave,Int.cast_zero,zero_div,zero_mul,add_zero,phase_zero,mul_one,
    Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [h.total g,norm_div,Complex.norm_natCast,Complex.ofReal_sum,div_le_iff₀ (g.width h.span)]
  exact hb.trans_eq (by ring)

lemma SmoothingRange.envelope (h : SmoothingRange X H A B e) (g : Grid X s) :
    Envelope X 2000 (rescale H (smooth X H A B))
      (constantOn (X-3*H-1) (X+3*H) (192/H)) := by
  have hp := g.width h.span
  have hh : (X:ℝ)^(0.65:ℝ) ≤ H :=
    (rpow_le_rpow_of_exponent_le g.base.le (by norm_num : (0.65:ℝ)≤0.665)).trans h.span.lower
  apply env_constant (by norm_num) h.span.order (g.include h.span (half_pos h.eps).le)
    (by positivity)
  · intro n
    by_cases hn : n ∈ Ioc (X-3*H-1) (X+3*H)
    · rw [constantOn,if_pos hn,rescale,norm_div,Complex.norm_natCast,Complex.norm_real,
        Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (h.window.size n) hp.le
    · have hz : smooth X H A B n = 0 := by
        by_contra hk
        exact hn (h.toIoc ▸ (show n ∈ outer X H from h.window.support n hk))
      simp [constantOn,rescale,hn,hz]
  · intro n hn
    obtain ⟨h₁,h₂⟩ := g.start h.span (half_pos h.eps).le hn
    exact_mod_cast (by omega : X ≤ 2000*n ∧ n ≤ 2000*X)
  · have hx := g.base
    gcongr
    norm_num
  · rw [h.span.card,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [h.span.length,hp]

lemma SmoothingRange.spread (h : SmoothingRange X H A B e) (g : Grid X s)
    (ht : (∑ q ∈ Icc 1 ⌊(X:ℝ)^(0.38:ℝ)⌋₊, (q.divisors.card:ℝ) *
      |(∑ n ∈ outer X H with q ∣ n, smooth X H A B n) -
       (∑ n ∈ outer X H, smooth X H A B n)/q|) ≤ η*H/log (X:ℝ)) :
    Transfer.spread X ⌊(X:ℝ)^(0.38:ℝ)⌋₊ (rescale H (smooth X H A B)) ≤ η/log (X:ℝ) := by
  simp only [Transfer.spread,h.loss g,← mul_div_assoc,← Finset.sum_div]
  rw [div_le_iff₀ (g.width h.span)]
  exact ht.trans_eq (by ring)

#print axioms SmoothingRange.energy
#print axioms SmoothingRange.envelope
#print axioms SmoothingRange.spread

end Transfer
end Erdos470.Elementary
end
