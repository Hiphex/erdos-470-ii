import ClusterArithmetic

/-!
# Counting at a single scale and throughout a band

At each scale we keep the offset shift, so both the excess and the distance
from 16 m³ satisfy two-sided estimates. The scale bands are disjoint in the
first prime, allowing us to add without multiplicity.
-/

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary
namespace Transfer
namespace Cluster
open Abundance

variable {X H A B y w i j p q m n t u b : ℕ} {e C : ℝ} {k : ℕ → ℝ}

def OneScale (m H : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ((4*m-2:ℕ):ℝ) ≤ 180000000*log ((4*m-2:ℕ):ℝ)^2*S.card ∧
    ∀ x ∈ S, Location m H x.1 x.2

def Samples (m : ℕ) (e : ℝ) : Prop :=
  ∀ H, onScale (4*m-2) H e → ∃ S, OneScale m H S

theorem samples :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 0.001 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ᶠ m : ℕ in atTop, (∑ d ∈ m.divisors, d)+1=2*m → Samples m e ∧
        (∀ j ∈ levels (4*m-2) e, onScale (4*m-2) (span (4*m-2) e j) e) := by
  obtain ⟨e₀,h₀,h₁,hb⟩ := band_variance (show (0:ℝ)<1/200000 by norm_num)
  refine ⟨e₀,h₀,h₁,?_⟩
  intro e he he₀
  have he' := he₀.trans h₁
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (((hb e he he₀).and (ev_sizes he he')).and (ev_levels he he'))
  filter_upwards [eventually_ge_atTop (M+4)] with m hm
  intro hσ
  rw [← _root_.PrimitiveWeird.sigma_mathlib (show 0 < m by omega)] at hσ
  obtain ⟨⟨hvar,hs⟩,hl⟩ := hM (4*m-2) (by omega)
  refine ⟨?_,hl⟩
  intro H h
  have h₂ := hs H h
  obtain ⟨S,hS,hp⟩ := many_shifted h₂ (radius_kernel _ _)
    (by linarith only [hvar H h])
  exact ⟨S,hS,fun x hx => shifted_location h₂ (by omega) hσ (by omega) (hp x hx)⟩

lemma count_adjust (hm : 4 ≤ m) (hx : X+2=4*m) (hC : 0 ≤ C)
    (h : (X:ℝ) ≤ C*log (X:ℝ)*n) :
    (m:ℝ) ≤ C*log (m:ℝ)*n := by
  have h2 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h3 : (X:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show X ≤ m^2 by nlinarith only [hx,hm])
  have h4 := log_le_log h2 h3
  rw [log_pow,Nat.cast_ofNat] at h4
  have h5 : 2*(m:ℝ) ≤ X := by exact_mod_cast (show 2*m ≤ X by omega)
  have h6 : (X:ℝ) ≤ C * (2*log (m:ℝ)) * n := h.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC) (by positivity))
  linarith only [h5,h6]

lemma count_adjust_sq (hm : 4 ≤ m) (hx : X+2=4*m)
    (h : (X:ℝ) ≤ 180000000*log (X:ℝ)^2*n) :
    (m:ℝ) ≤ 360000000*log (m:ℝ)^2*n := by
  have h1 : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have h3 : (X:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show X ≤ m^2 by nlinarith only [hx,hm])
  have h4 := log_le_log (by positivity) h3
  rw [log_pow,Nat.cast_ofNat] at h4
  have h5 : 2*(m:ℝ) ≤ X := by exact_mod_cast (show 2*m ≤ X by omega)
  have h6 : (X:ℝ) ≤ 180000000 * (2*log (m:ℝ))^2 * n := h.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_pos h1).le h4 2) (by norm_num)) (by positivity))
  linarith only [h5,h6]

lemma disjoint_location (h₁ : Location m (span X e i) p q)
    (h₂ : Location m (span X e j) p q) : i=j := by
  have hi := h₁.left
  have hj := h₂.left
  rcases lt_trichotomy i j with h|h|h
  · have := span_separated X e h
    omega
  · exact h
  · have := span_separated X e h
    omega

lemma across (hm : 4 ≤ m) (he : 0 < e) (ha : Samples m e)
    (hl : ∀ j ∈ levels (4*m-2) e, onScale (4*m-2) (span (4*m-2) e j) e) :
    ∃ S : Finset (ℕ × ℕ), (m:ℝ) ≤ (16*180000000/e)*log (m:ℝ)*S.card ∧
      ∀ x ∈ S, ∃ H : ℕ, onScale (4*m-2) H e ∧ Location m H x.1 x.2 := by
  classical
  let X := 4*m-2
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by unfold X; omega)
  have h (j : ℕ) (hj : j ∈ levels X e) : ∃ S, OneScale m (span X e j) S :=
    ha _ (hl j hj)
  have hw := log_pos hx
  let S := fun j => if hj : j ∈ levels X e then Classical.choose (h j hj) else ∅
  have hS (j : ℕ) (hj : j ∈ levels X e) : OneScale m (span X e j) (S j) := by
    simp only [S, dif_pos hj]
    exact Classical.choose_spec (h j hj)
  let T := (levels X e).biUnion S
  have hd : Set.PairwiseDisjoint (↑(levels X e)) S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hij (disjoint_location ((hS i hi).2 x hx) ((hS j hj).2 x hx'))
  have hc : T.card = ∑ j ∈ levels X e, (S j).card := card_biUnion hd
  have ht : ((levels X e).card:ℝ)*X ≤ 180000000*log (X:ℝ)^2*T.card := by
    calc
      _ = ∑ _ ∈ levels X e, (X:ℝ) := by simp
      _ ≤ ∑ j ∈ levels X e, 180000000 * log (X:ℝ)^2 * (S j).card :=
        sum_le_sum fun j hj => (hS j hj).1
      _ = _ := by rw [hc,Nat.cast_sum,mul_sum]
  refine ⟨T,?_,?_⟩
  · apply count_adjust (X:=X) hm (by unfold X; omega) (by positivity)
    apply le_of_mul_le_mul_left _ (mul_pos he hw)
    calc
      _ ≤ 16 * ((levels X e).card:ℝ) * X :=
        mul_le_mul_of_nonneg_right (levels_card _ _) (by positivity)
      _ = 16*(((levels X e).card:ℝ) * X) := by ring
      _ ≤ 16*(180000000*log (X:ℝ)^2*T.card) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp
  · intro x hx
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hx
    exact ⟨_,hl j hj,(hS j hj).2 x hx'⟩

def At (m H n : ℕ) : Prop :=
  PrimitiveWeird n ∧ ∃ p q, m*p*q=n ∧ Location m H p q

def Snapshot (m : ℕ) (e : ℝ) : Prop :=
  (∀ H : ℕ, onScale (4*m-2) H e →
    ∃ T : Finset ℕ, (m:ℝ) ≤ 360000000*log (m:ℝ)^2*T.card ∧
      ∀ n ∈ T, At m H n) ∧
  (∃ T : Finset ℕ, (m:ℝ) ≤ (16*180000000/e)*log (m:ℝ)*T.card ∧
    ∀ n ∈ T, ∃ H : ℕ, onScale (4*m-2) H e ∧ At m H n)

theorem at_product (h : Location m H p q) : At m H (m*p*q) :=
  ⟨h.family.2.2.2.2.2.2.2.2.2,_,_,rfl,h⟩

/-- At every sufficiently small fixed positive e, each sufficiently large
almost-perfect base supplies a family at every scale and a larger family
if all scales are allowed. -/
theorem snapshots :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 0.001 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ᶠ m : ℕ in atTop, (∑ d ∈ m.divisors, d)+1=2*m → Snapshot m e := by
  obtain ⟨e₀,h₀,h₁,hb⟩ := samples
  refine ⟨e₀,h₀,h₁,?_⟩
  intro e he he₀
  filter_upwards [hb e he he₀,eventually_ge_atTop 4] with m h hm
  intro hσ
  obtain ⟨hs,hl⟩ := h hσ
  have hm' : 0 < m := by omega
  constructor
  · intro H hH
    obtain ⟨S,hS,hp⟩ := hs H hH
    refine ⟨S.image (fun x => m*x.1*x.2),?_,?_⟩
    · rw [card_image_of_injOn (no_repetition hm' (fun x h => (hp x h).family))]
      exact count_adjust_sq hm (by omega) hS
    · intro n hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      exact at_product (hp x hx)
  · obtain ⟨S,hS,hp⟩ := across hm he hs hl
    have hf (x) (hx : x ∈ S) : Family m x.1 x.2 := by
      obtain ⟨_,_,h⟩ := hp x hx
      exact h.family
    refine ⟨S.image (fun x => m*x.1*x.2),?_,?_⟩
    · rwa [card_image_of_injOn (no_repetition hm' hf)]
    · intro n hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      obtain ⟨H,hH,hh⟩ := hp x hx
      exact ⟨H,hH,at_product hh⟩

#check snapshots
#print axioms snapshots

end Cluster

end Transfer
end Erdos470.Elementary
end
