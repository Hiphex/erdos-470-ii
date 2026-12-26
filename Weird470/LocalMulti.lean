module

public import Weird470.LocalPairs

/-!
# Combining disjoint scales

Each first prime is separated from X by a distance in (H,3H].
A factor of four between successive scales ensures that the ordered
pairs from different scales are distinct. Summing the counts gains
one factor of log X.
-/

@[expose] public section

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary.Transfer
namespace Abundance

variable {X H A B y w i j p q : ℕ} {e C : ℝ} {k : ℕ → ℝ}


theorem unique_level (h₁ : Qualifies X (span X e i) p q)
    (h₂ : Qualifies X (span X e j) p q) : i = j := by
  obtain ⟨_,_,_,_,_,_,hi,hi',_⟩ := h₁
  obtain ⟨_,_,_,_,_,_,hj,hj',_⟩ := h₂
  rcases lt_trichotomy i j with h|h|h
  · have := span_separated X e h
    omega
  · exact h
  · have := span_separated X e h
    omega

def Close (X p q : ℕ) : Prop :=
  ∃ H, Qualifies X H p q ∧ 10000*H ≤ X ∧ 2700*(H*H*H) ≤ X*X

def Numerous (X : ℕ) (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (X:ℝ) ≤ C*log (X:ℝ)*S.card ∧
    ∀ x ∈ S, Close X x.1 x.2

def AtScale (X H : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (X:ℝ) ≤ 180000000*log (X:ℝ)^2*S.card ∧
    ∀ x ∈ S, Qualifies X H x.1 x.2 ∧ 10000*H ≤ X ∧ 2700*(H*H*H) ≤ X*X

theorem combined (hx : 1 < (X:ℝ)) (he : 0 < e)
    (h : ∀ j ∈ levels X e, ∃ S, AtScale X (span X e j) S) :
    Numerous X (16*180000000/e) := by
  classical
  have hw := log_pos hx
  have hall (j : ℕ) : ∃ S, j ∈ levels X e → AtScale X (span X e j) S := by
    by_cases hj : j ∈ levels X e
    · obtain ⟨S,hS⟩ := h j hj
      exact ⟨S,fun _ => hS⟩
    · exact ⟨∅,fun hj' => False.elim (hj hj')⟩
  choose S hS using hall
  let T := (levels X e).biUnion S
  have hd : Set.PairwiseDisjoint (↑(levels X e)) S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hij (unique_level ((hS i hi).2 x hx).1 ((hS j hj).2 x hx').1)
  have hc : T.card = ∑ j ∈ levels X e, (S j).card := card_biUnion hd
  have ht : ((levels X e).card:ℝ)*X ≤ 180000000*log (X:ℝ)^2*T.card := by
    calc
      _ = ∑ _ ∈ levels X e, (X:ℝ) := by simp
      _ ≤ ∑ j ∈ levels X e, 180000000 * log (X:ℝ)^2 * (S j).card :=
        sum_le_sum fun j hj => (hS j hj).1
      _ = _ := by rw [hc,Nat.cast_sum,mul_sum]
  refine ⟨T,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos he hw)
    calc
      _ ≤ 16 * ((levels X e).card:ℝ) * X :=
        mul_le_mul_of_nonneg_right (levels_card _ _) (by positivity)
      _ = 16*(((levels X e).card:ℝ) * X) := by ring
      _ ≤ 16*(180000000*log (X:ℝ)^2*T.card) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp
  · intro x hx
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hx
    exact ⟨_,(hS j hj).2 x hx'⟩

theorem numerous (h : LocalVariance) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Numerous X C := by
  obtain ⟨e,he,he',hv⟩ := h
  refine ⟨16*180000000/e,by positivity,?_⟩
  filter_upwards [ev_pow_one,hv,ev_sizes he he',ev_levels he he'] with X hx hvar hs hl
  apply combined hx he
  intro j hj
  have hh := hl j hj
  have s := hs _ hh
  obtain ⟨S,hS,hp⟩ := s.many_pairs (radius_kernel _ _) (hvar _ hh)
  exact ⟨S,hS,fun x h => ⟨hp x h,s.short,s.cubic⟩⟩


end Abundance
end Erdos470.Elementary.Transfer
end
