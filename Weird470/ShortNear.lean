module

public import Weird470.ShortDivisors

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


variable {m r : ℕ} {f : ℕ → ℝ}

structure Spaced (X : ℕ) (s : ℝ) (f : ℕ → ℝ) : Prop where
  low : ∀ q ∈ Icc 1 (upto X), f q * s^331 ≤ q
  ratio : ∀ q r : ℕ, q ≤ r → f q * r ≤ f r * q

def closeAt (X : ℕ) (s : ℝ) (f : ℕ → ℝ) (m : ℕ) :=
  (Icc 1 (upto X)).filter (fun q => |f q - m| ≤ 1/s^34)

def indices (s : ℝ) := Icc 1 ⌊s^290⌋₊

def near (X : ℕ) (s : ℝ) (f : ℕ → ℝ) :=
  (indices s).biUnion (closeAt X s f)

lemma Grid.step (g : Grid X s) {n : ℕ} (hn : 1 ≤ n) : 10000 ≤ s^n :=
  g.large.trans (le_self_pow₀ g.one (by omega))

lemma Grid.tolerance (g : Grid X s) : 1/s^34 ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [g.step (by decide : 1 ≤ 34)]

lemma Spaced.idx (h : Spaced X s f) (g : Grid X s) (hm : 1 ≤ m)
    (hq : q ∈ closeAt X s f m) : m ∈ indices s ∧ s^330 ≤ (q:ℝ) := by
  have hs := g.pos
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans g.tolerance)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := h.low _ hq
  have hl : (1/2:ℝ) ≤ f q := by linarith
  have hu : f q ≤ s^289 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<s^331)
    rw [← pow_add]
    exact hh.trans ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans g.level)
  constructor
  · have hu' : (m:ℝ) ≤ s^290 := by
      rw [pow_succ]
      nlinarith only [h₁,hu,g.step (by decide : 1 ≤ 289),g.large]
    exact mem_Icc.mpr ⟨hm,Nat.le_floor hu'⟩
  · apply le_trans _ hh
    rw [pow_succ s 330]
    have he' : 1 ≤ f q * s := by nlinarith only [hl,g.large]
    exact (show s^330 = 1*s^330 by ring).trans_le
      ((mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ s^330)).trans_eq (by ring))

lemma close_spread {l r m t : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hm : 1 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h₁ : m-t ≤ a) (h₂ : b ≤ m+t) (h : a*r ≤ b*l) :
    (r-l)*m ≤ 4*t*l := by
  have h₃ := (mul_le_mul_of_nonneg_right h₁ hr).trans (h.trans
    (mul_le_mul_of_nonneg_right h₂ hl))
  by_cases hh : r ≤ l
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (by linarith : 0 ≤ m)).trans (by positivity)
  have h₄ : r ≤ 3*l := by
    linarith only [h₃,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (le_of_not_ge hh)),
      mul_le_mul_of_nonneg_right ht' (add_nonneg hl hr)]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ ht]

lemma Spaced.weight (h : Spaced X s f) (g : Grid X s) (hm : 1 ≤ m) :
    (∑ q ∈ closeAt X s f m, (q:ℝ)⁻¹) ≤ 1/s^330 + (4/s^34)*(m:ℝ)⁻¹ := by
  let S := closeAt X s f m
  change (∑ q ∈ S, (q:ℝ)⁻¹) ≤ _
  have hs := g.pos
  by_cases hh : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
    positivity
  let l := S.min' hh
  let r := S.max' hh
  have hl : l ∈ S := min'_mem _ _
  have hr : r ∈ S := max'_mem _ _
  have hl₀ := (mem_Icc.mp (mem_filter.mp hl).1).1
  have hmin : s^330 ≤ (l:ℝ) := (h.idx g hm hl).2
  have h₀ : l ≤ r := le_max' _ _ hl
  have hu : S ⊆ Icc l r :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have hc : (S.card:ℝ) ≤ r+1-(l:ℝ) := by
    have hu' := card_le_card hu
    rw [Nat.card_Icc] at hu'
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : S.card+l ≤ r+1)
  have h₁ := (abs_le.mp (mem_filter.mp hl).2).1
  have h₂ := (abs_le.mp (mem_filter.mp hr).2).2
  have hw := close_spread (Nat.cast_nonneg (α:=ℝ) l) (Nat.cast_nonneg r)
    (by exact_mod_cast hm : (1:ℝ) ≤ m) (by positivity) g.tolerance
    (by linarith only [h₁] : (m:ℝ) - 1/s^34 ≤ f l)
    (by linarith only [h₂] : f r ≤ m + 1/s^34) (h.ratio l r h₀)
  have hq : ((r:ℝ)-l)/l ≤ (4/s^34)*(m:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [← mul_div_assoc,mul_one] using hw
  have he : (∑ q ∈ S, (q:ℝ)⁻¹) ≤ ∑ _ ∈ S, (l:ℝ)⁻¹ := by
    refine sum_le_sum ?_
    intro q hq'
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ)<l) (Nat.cast_le.mpr (mem_Icc.mp (hu hq')).1)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at he
  apply (he.trans (div_le_div_of_nonneg_right hc (by positivity))).trans
  rw [show (r:ℝ)+1-l = 1+(r-l:ℝ) by ring,add_div]
  exact add_le_add (one_div_le_one_div_of_le (by positivity) hmin) hq

lemma reciprocal_union {ι : Type} (S : Finset ι) (U : ι → Finset ℕ) :
    (∑ q ∈ S.biUnion U, (q:ℝ)⁻¹) ≤ ∑ i ∈ S, ∑ q ∈ U i, (q:ℝ)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have he := sum_union_inter (s₁:=U i) (s₂:=S.biUnion U) (f:=fun q : ℕ => (q:ℝ)⁻¹)
    have hh : 0 ≤ ∑ q ∈ U i ∩ S.biUnion U, (q:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    linarith only [ih,he,hh]

lemma Spaced.near_sum (h : Spaced X s f) (g : Grid X s) :
    (∑ q ∈ near X s f, (q:ℝ)⁻¹) ≤ 1/s^32 := by
  have hs := g.pos
  have hc : ((indices s).card:ℝ) ≤ s^290 := by
    simp only [indices,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hr : (∑ m ∈ indices s, (m:ℝ)⁻¹) ≤ s := by
    apply g.harmonic
    rw [← g.full]
    exact (Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ g.one (by decide))
  apply (reciprocal_union (indices s) (closeAt X s f)).trans
  apply (sum_le_sum (s:=indices s) (fun m hm => h.weight g (mem_Icc.mp hm).1)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/s^330))
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4/s^34))).trans
  have hu := pow_le_pow_right₀ g.one (by decide : 33 ≤ 40)
  calc
    _ = 1/s^40 + 4/s^33 := by field_simp
    _ ≤ 1/s^33 + 4/s^33 := add_le_add_left (one_div_le_one_div_of_le (by positivity) hu) _
    _ ≤ _ := by
      field_simp
      linarith only [g.large]

lemma Spaced.bad (h : Spaced X s f) (g : Grid X s) (hq : q ∈ Icc 1 (upto X))
    (hm : 1 ≤ m) (hm' : |f q - m| ≤ 1/s^34) : q ∈ near X s f := by
  have hh : q ∈ closeAt X s f m := mem_filter.mpr ⟨hq,hm'⟩
  exact mem_biUnion.mpr ⟨m,(h.idx g hm hh).1,hh⟩

end Transfer
end Erdos470.Elementary
end
