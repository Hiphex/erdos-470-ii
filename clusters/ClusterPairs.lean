import ClusterVariance

/-!
# Moving the right window by A

The left window stays in place. Translating the second window by one
width forces the difference of the two offsets to lie between A and 3A.
This will give matching lower and upper bounds for the excess at each scale.
-/

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary
namespace Transfer
namespace Cluster
open Abundance

variable {X H A B y w i j p q m n t u b : ℕ} {e C : ℝ} {k : ℕ → ℝ}

def avoid (X H A : ℕ) (k : ℕ → ℝ) : Finset ℕ :=
  bad X H A k ∪ (bad X H A k).image (· + A)

theorem few_avoid
    (hv : 200000*(∑ y ∈ centers X H, (fluct X H A k y)^2) ≤ (H:ℝ)) :
    25000*(avoid X H A k).card ≤ H := by
  have hc : ((bad X H A k).card:ℝ) ≤ 4 * ∑ y ∈ centers X H, (fluct X H A k y)^2 := by
    calc
      _ = ∑ _ ∈ bad X H A k, (1:ℝ) := by simp
      _ ≤ ∑ y ∈ bad X H A k, 4 * (fluct X H A k y)^2 := by
        apply sum_le_sum
        intro u hu
        have h := (mem_filter.mp hu).2
        nlinarith only [h,sq_nonneg (fluct X H A k u + 1/2)]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
          (by norm_num)
  have hb : 50000 * ((bad X H A k).card:ℝ) ≤ (H:ℝ) := by linarith only [hv,hc]
  have hcard : 50000*(bad X H A k).card ≤ H := by exact_mod_cast hb
  have hun : (avoid X H A k).card ≤ (bad X H A k).card + (bad X H A k).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  omega

def shiftChoices (X H A w : ℕ) := Abundance.box X H A (X-w) ×ˢ Abundance.box X H A (X+w-A)
def shiftPairs (X H A : ℕ) (F : Finset ℕ) :=
  (offsets X H F).biUnion (shiftChoices X H A)

theorem shift_overlap (hx : 10000*H ≤ X) (A : ℕ) (F : Finset ℕ) :
    (∑ w ∈ offsets X H F, (shiftChoices X H A w).card) ≤ (shiftPairs X H A F).card * (A+1) := by
  classical
  let T := (offsets X H F).sigma (shiftChoices X H A)
  let f (x : Σ _ : ℕ, ℕ × ℕ) := (x.2, X - x.2.1 - x.1)
  have ok (x : Σ _ : ℕ, ℕ × ℕ) (hxT : x ∈ T) :
      x.1 ≤ X-x.2.1 ∧ X-x.2.1 ≤ x.1 + A := by
    obtain ⟨hw,h⟩ := mem_sigma.mp hxT
    have h1 := (mem_Ioc.mp (mem_filter.mp hw).1).2
    have h2 := (mem_filter.mp (mem_product.mp h).1).2
    omega
  have hf : Set.MapsTo f ↑T ↑(shiftPairs X H A F ×ˢ range (A+1)) := by
    intro x h
    obtain ⟨hw,hc⟩ := mem_sigma.mp h
    have hk := ok x h
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨x.1,hw,hc⟩, mem_range.mpr (by unfold f; omega)⟩
  have hi : Set.InjOn f ↑T := by
    rintro ⟨a,pq⟩ ha ⟨b,rs⟩ hb he
    have ha' := ok _ ha
    have hb' := ok _ hb
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨rfl,hd⟩ := he
    have hab : a = b := by simp only at ha' hb'; omega
    rw [hab]
  have h := card_le_card_of_injOn f hf hi
  simpa only [T,card_sigma,card_product,card_range] using h

def Centered (X H A p q : ℕ) : Prop :=
  Qualifies X H p q ∧ A ≤ (X-p)-(q-X) ∧ (X-p)-(q-X) ≤ 3*A

lemma spacing (s : Abundance.Sizes X H A) : 2*A ≤ H := by
  have hi : H*(1000*A) ≤ H*H := by
    rw [← mul_assoc,mul_comm H 1000]
    exact s.a1.trans s.long
  have hh := Nat.le_of_mul_le_mul_left hi s.h_pos
  omega

section
variable (s : Abundance.Sizes X H A)
include s

theorem shift_good {F : Finset ℕ} (h : (p,q) ∈ shiftPairs X H A F) :
    Centered X H A p q := by
  classical
  obtain ⟨w,hw,hb⟩ := mem_biUnion.mp h
  obtain ⟨h₀,_,_,b,hlo,hhi⟩ := mem_filter.mp hw
  obtain ⟨hw₁,hw₂⟩ := mem_Ioc.mp h₀
  obtain ⟨hp,hq⟩ := mem_product.mp hb
  obtain ⟨_,hpp,hpl,hpr⟩ := mem_filter.mp hp
  obtain ⟨_,hqq,hql,hqr⟩ := mem_filter.mp hq
  change Nat.Prime p at hpp
  change Nat.Prime q at hqq
  change p ≤ X-w at hpl
  change X-w ≤ p+A at hpr
  change q ≤ X+w-A at hql
  change X+w-A ≤ q+A at hqr
  have hA := spacing s
  have hx := s.short
  have hh := s.h_pos
  have h₁ : X-p ≤ 3*H := by omega
  have h₂ : (X-p)-(q-X) ≤ 3*A := by omega
  have h₃ : 100*(((X-p)-(q-X))*(X-p)) ≤ X := by
    linarith only [Nat.mul_le_mul h₂ h₁, s.a1]
  have h₄ : 100*((X-p)*(X-p)*(X-p)) ≤ X*X := by
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) h₁, s.cubic]
  refine ⟨?_,by omega,h₂⟩
  exact ⟨hpp,hqq,by omega,by omega,by omega,by omega,by omega,h₁,by omega,w,b,
    by omega,by omega,by omega,by omega,by omega,by omega,h₃,h₄,hlo,hhi⟩

theorem shift_choice_lower (hk : Kernel A k) (ho : w ∈ offsets X H (avoid X H A k)) :
    ((A:ℝ)+1)^2 ≤ 36*log (X:ℝ)^2*(shiftChoices X H A w).card := by
  classical
  obtain ⟨hw,h₁,h₂,_⟩ := mem_filter.mp ho
  have hr := mem_Ioc.mp hw
  have hh := s.short
  have hw0 : 0 ≤ log (X:ℝ) := (log_pos s.x).le
  have hA := spacing s
  have hh₁ : X-w ∉ bad X H A k := fun h => h₁ (mem_union_left _ h)
  have hh₂ : X+w-A ∉ bad X H A k := fun h =>
    h₂ (mem_union_right _ (mem_image.mpr ⟨X+w-A,h,by omega⟩))
  have hp := box_lower hk hw0
    (show X-w ∈ centers X H from mem_Icc.mpr (by omega)) hh₁
  have hq := box_lower hk hw0
    (show X+w-A ∈ centers X H from mem_Icc.mpr (by omega)) hh₂
  have hw' := log_pos s.x
  rw [shiftChoices,card_product,Nat.cast_mul,sq]
  apply (mul_le_mul hp hq (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem shift_pairs_lower (hk : Kernel A k) (hv : 200000*(∑ y ∈ centers X H,
    (fluct X H A k y)^2) ≤ (H:ℝ)) :
    (X:ℝ) ≤ 180000000*log (X:ℝ)^2*(shiftPairs X H A (avoid X H A k)).card := by
  let F := avoid X H A k
  have hoff : (H:ℝ) ≤ 5000 * ((offsets X H F).card:ℝ) := by
    exact_mod_cast offsets_card s.h_pos s.short s.long s.a1 s.a2 (few_avoid hv)
  have hsum : ((offsets X H F).card:ℝ)*((A:ℝ)+1)^2 ≤
      36*log (X:ℝ)^2 * ((shiftPairs X H A F).card*((A:ℝ)+1)) := by
    calc
      _ = ∑ _ ∈ offsets X H F, ((A:ℝ)+1)^2 := by simp
      _ ≤ ∑ w ∈ offsets X H F, 36*log (X:ℝ)^2*(shiftChoices X H A w).card :=
        sum_le_sum fun _ h => shift_choice_lower s hk h
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast shift_overlap s.short A F
  have ha : (X:ℝ) ≤ 1000*(H:ℝ)*((A:ℝ)+1) := by exact_mod_cast s.a2.le
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < A+1)
  calc
    _ ≤ 1000*(H:ℝ)*((A:ℝ)+1)*((A:ℝ)+1) := by gcongr
    _ = 1000*H*((A:ℝ)+1)^2 := by ring
    _ ≤ 1000*(5000*((offsets X H F).card:ℝ))*((A:ℝ)+1)^2 := by gcongr
    _ = 5000000*(((offsets X H F).card:ℝ)*((A:ℝ)+1)^2) := by ring
    _ ≤ 5000000*(36*log (X:ℝ)^2 * ((shiftPairs X H A F).card*((A:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by unfold F; ring

theorem many_shifted (hk : Kernel A k)
    (hv : 200000*(∑ y ∈ centers X H, (fluct X H A k y)^2) ≤ (H:ℝ)) :
    ∃ S : Finset (ℕ × ℕ), (X:ℝ) ≤ 180000000 * log (X:ℝ)^2 * S.card ∧
      ∀ x ∈ S, Centered X H A x.1 x.2 :=
  ⟨_,shift_pairs_lower s hk hv,fun _ h => shift_good s h⟩

end

#print axioms many_shifted

end Cluster

end Transfer
end Erdos470.Elementary
end
