module

public import Weird470.ShortSums
public import Weird470.ShortNormTarget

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


variable {C' : ℝ} {F' : ℕ → ℂ} {G' : ℕ → ℝ}

lemma Envelope.sub (h : Envelope X C F G) (h' : Envelope X C' F' G')
    (hc : 0 ≤ C) (hc' : 0 ≤ C') :
    Envelope X (C+C') (fun n => F n - F' n) (fun n => G n + G' n) := by
  constructor
  · intro n
    exact (norm_sub_le _ _).trans (add_le_add (h.cover _) (h'.cover _))
  · intro n hn
    by_cases hm : G n = 0
    · obtain ⟨h₁,h₂⟩ := h'.bounds n (by simpa [hm] using hn)
      exact ⟨h₁.trans (by gcongr; linarith),h₂.trans (by gcongr; linarith)⟩
    · obtain ⟨h₁,h₂⟩ := h.bounds n hm
      exact ⟨h₁.trans (by gcongr; linarith),h₂.trans (by gcongr; linarith)⟩
  · intro n
    rw [add_div]
    exact add_le_add (h.size n) (h'.size n)
  · rw [sum_add_distrib]
    exact add_le_add h.mass h'.mass
  · intro q hq
    rw [sum_add_distrib,sum_add_distrib,add_div,add_div,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h.exact_count q hq) (h'.exact_count q hq))

def constantOn (u v : ℕ) (a : ℝ) (n : ℕ) := if n ∈ Ioc u v then a else 0

lemma env_constant (hc : 0 ≤ C) (hu : u ≤ v) (hs : Ioc u v ⊆ sample X)
    (ha : 0 ≤ a) (hf : ∀ n, ‖F n‖ ≤ constantOn u v a n)
    (hb : ∀ n ∈ Ioc u v, (X:ℝ) ≤ C*n ∧ (n:ℝ) ≤ C*X)
    (hw : a ≤ C/(X:ℝ)^(0.65:ℝ)) (hl : ((Ioc u v).card:ℝ)*a ≤ C) :
    Envelope X C F (constantOn u v a) := by
  refine ⟨hf,?_,?_,?_,?_⟩
  · intro n hn
    exact hb n (by by_contra hh; exact hn (ite_eq_right hh))
  · intro n
    unfold constantOn
    split
    · exact hw
    · positivity
  · unfold constantOn
    rw [local_sum hs (fun _ => a),sum_const,nsmul_eq_mul]
    exact hl
  · intro q hq
    unfold constantOn
    rw [local_sum hs (fun _ => a),local_progression hs (fun _ => a),
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      show ((Ioc u v).card:ℝ)*a/q = ((Ioc u v).card:ℝ)/q*a by ring,
      ← sub_mul,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left ha (prog_diff hu hq)).trans hw

lemma Grid.short_envelope (g : Grid X s) (h : LocalRange X H u v e)
    (he : 0 ≤ e) (c β : ℝ) :
    Envelope X 8 (short X H u v c β) (constantOn u v (1/H)) := by
  have hw := g.width h
  have hh : (X:ℝ)^(0.65:ℝ) ≤ H :=
    (rpow_le_rpow_of_exponent_le g.base.le (by norm_num : (0.65:ℝ)≤0.665)).trans h.lower
  apply env_constant (by norm_num) h.order (g.include h he) (by positivity)
  · intro n
    by_cases hn : n ∈ Ioc u v <;> simp [short,constantOn,hn,shortPhase]
  · intro n hn
    obtain ⟨h₁,h₂⟩ := g.start h he hn
    exact_mod_cast (by omega : X ≤ 8*n ∧ n ≤ 8*X)
  · have hx := g.base
    exact (one_div_le_one_div_of_le (by positivity) hh).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [h.card,← mul_div_assoc,mul_one,div_le_iff₀ hw]
    exact h.length

def farEnd (X : ℕ) (B : ℝ) := ⌊exp B * (X:ℝ)⌋₊

lemma far_lower (X : ℕ) (hb : 1 ≤ b) : X ≤ farEnd X b :=
  Nat.le_floor (le_mul_of_one_le_left (by positivity) (one_le_exp (by linarith)))

lemma far_include (hh : exp b ≤ X) : Ioc X (farEnd X b) ⊆ sample X := by
  have h : farEnd X b ≤ X^2 := by
    have hr := (Nat.floor_le (by positivity : 0 ≤ exp b * (X:ℝ))).trans
      (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
    rw [← sq] at hr
    exact_mod_cast hr
  exact Ioc_subset_Ioc (Nat.zero_le X) h

lemma broad_envelope (hx : 1 < (X:ℝ)) (hb : 1 ≤ b) (hh : exp b ≤ X)
    (ha : |a| ≤ 8) :
    Envelope X (8*exp b) (fun n => (a:ℂ)*broad X b n)
      (constantOn X (farEnd X b) (8/X)) := by
  have he := one_le_exp (show 0 ≤ b by linarith)
  have hc : 8 ≤ 8*exp b := by linarith
  have hC : 1 ≤ 8*exp b := by linarith
  have ht : (farEnd X b:ℝ) ≤ exp b * X := Nat.floor_le (by positivity)
  apply env_constant (by positivity) (far_lower X hb) (far_include hh) (by positivity)
  · intro n
    unfold constantOn broad farEnd
    split
    · rename_i hn
      have h₁ := (mem_Ioc.mp hn).1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,norm_one,Complex.norm_natCast,
        ← mul_div_assoc,mul_one]
      exact (div_le_div_of_nonneg_right ha (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h₁.le))
    · simp
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact ⟨(Nat.cast_le.mpr h₁.le).trans (le_mul_of_one_le_left (by positivity) hC),
      (Nat.cast_le.mpr h₂).trans (ht.trans
        (mul_le_mul_of_nonneg_right (by linarith : exp b ≤ 8*exp b) (by positivity)))⟩
  · exact (div_le_div_of_nonneg_right hc (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.65:ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)))
  · rw [Nat.card_Ioc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hl := (Nat.cast_le.mpr (Nat.sub_le (farEnd X b) X)).trans ht
    linarith only [hl]

lemma Grid.ratio (g : Grid X s) (h : LocalRange X H u v e) (hb : 1 ≤ b) :
    |((v:ℝ)-u)/((H:ℝ)*b)| ≤ 8 := by
  have hw := g.width h
  have h₀ : 0 ≤ (v:ℝ)-u := sub_nonneg.mpr (Nat.cast_le.mpr h.order)
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact h.length.trans (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hb)

lemma Grid.compare_envelope (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hb : 1 ≤ b) (hh : exp b ≤ X) :
    Envelope X (8+8*exp b) (compareTest X H u v b)
      (fun n => constantOn u v (1/H) n + constantOn X (farEnd X b) (8/X) n) :=
  (g.short_envelope h he 0 0).sub (broad_envelope g.base hb hh (g.ratio h hb))
    (by norm_num) (by positivity)

end Transfer
end Erdos470.Elementary
end
