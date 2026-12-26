module

public import Weird470.LocalScales

/-!
# Counting pairs at one admissible scale

The variance estimate leaves few exceptional centers. Each retained
offset gives a Cartesian product of prime boxes. The overlap map
bounds how often the same ordered pair can occur.
-/

@[expose] public section

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary.Transfer
namespace Abundance

variable {X H A B y w i j p q : ℕ} {e C : ℝ} {k : ℕ → ℝ}


def box (X H A y : ℕ) : Finset ℕ :=
  (outer X H).filter fun n => n.Prime ∧ n ≤ y ∧ y ≤ n + A

def bad (X H A : ℕ) (k : ℕ → ℝ) : Finset ℕ :=
  (centers X H).filter fun y => fluct X H A k y < -1/2

theorem few_bad
    (hv : 100000*(∑ y ∈ centers X H, (fluct X H A k y)^2) ≤ (H:ℝ)) :
    25000*(bad X H A k).card ≤ H := by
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
  have hb : 25000 * ((bad X H A k).card:ℝ) ≤ (H:ℝ) := by linarith only [hv,hc]
  exact_mod_cast hb

theorem box_lower (hk : Kernel A k) (hw : 0 ≤ log (X:ℝ)) (hy : y ∈ centers X H)
    (h : y ∉ bad X H A k) :
    (A:ℝ)+1 ≤ 6 * log (X:ℝ) * (box X H A y).card := by
  have h0 : -1/2 ≤ fluct X H A k y := not_lt.mp (fun hc => h (mem_filter.mpr ⟨hy,hc⟩))
  have h1 : (∑ n ∈ outer X H with Nat.Prime n, entry A k y n) =
      ∑ n ∈ box X H A y, entry A k y n := by
    symm
    apply sum_subset
    · intro n hn
      obtain ⟨h₁,h₂,_,_⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨h₁,h₂⟩
    intro n hn hne
    by_contra hh
    exact hne (mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2, entry_support hh⟩)
  unfold fluct at h0
  rw [h1] at h0
  have h2 : (∑ n ∈ box X H A y, entry A k y n) ≤
      (box X H A y).card * (3/((A:ℝ)+1)) := by
    simpa using sum_le_sum (s := box X H A y) (fun n _ => entry_bound hk y n)
  have h3 : (1:ℝ)/2 ≤ log (X:ℝ)*((box X H A y).card*(3/((A:ℝ)+1))) :=
    le_trans (by linarith only [h0]) (mul_le_mul_of_nonneg_left h2 hw)
  field_simp at h3
  linarith only [h3]

/-- Offsets in the square-phase window with two good centers. -/
def offsets (X H : ℕ) (F : Finset ℕ) : Finset ℕ := by
  classical
  exact (Ioc H (2*H)).filter fun w => X-w ∉ F ∧ X+w ∉ F ∧
    ∃ b : ℕ, 5*(b*X)+X < 5*(w*w) ∧ 4*(w*w) < 4*(b*X)+X

theorem offsets_card (hh : 0 < H) (hx : 10000*H ≤ X)
    (hb : X ≤ H*H) (ha : 1000*H*A ≤ X) (ha' : X < 1000*H*(A+1))
    {F : Finset ℕ} (he : 25000*F.card ≤ H) :
    H ≤ 5000 * (offsets X H F).card := by
  classical
  let D := F.image (fun y => X-y) ∪ F.image (fun y => y-X)
  by_contra! hs
  have hd : D.card ≤ 2*F.card := by
    have hl : (F.image (fun y => X-y)).card ≤ F.card := card_image_le
    have hr : (F.image (fun y => y-X)).card ≤ F.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  have hsize : 2500*(D ∪ offsets X H F).card ≤ H := by
    have := card_union_le D (offsets X H F)
    omega
  obtain ⟨w,b,hw,h₁,h₂,h₃,h₄⟩ := avoid_exceptions hh hx hb ha ha' _ hsize
  have hL : X-w ∉ F := fun h => hw (mem_union_left _
    (mem_union_left _ (mem_image.mpr ⟨X-w,h,by omega⟩)))
  have hR : X+w ∉ F := fun h => hw (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨X+w,h,by omega⟩)))
  exact hw (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,hL,hR,b,h₃,h₄⟩))

def choices (X H A w : ℕ) := box X H A (X-w) ×ˢ box X H A (X+w)
def pairs (X H A : ℕ) (F : Finset ℕ) :=
  (offsets X H F).biUnion (choices X H A)

theorem overlap_bound (hx : 10000*H ≤ X) (A : ℕ) (F : Finset ℕ) :
    (∑ w ∈ offsets X H F, (choices X H A w).card) ≤ (pairs X H A F).card * (A+1) := by
  classical
  let T := (offsets X H F).sigma (choices X H A)
  let f (x : Σ _ : ℕ, ℕ × ℕ) := (x.2, X - x.2.1 - x.1)
  have ok (x : Σ _ : ℕ, ℕ × ℕ) (hxT : x ∈ T) :
      x.1 ≤ X-x.2.1 ∧ X-x.2.1 ≤ x.1 + A := by
    obtain ⟨hw,h⟩ := mem_sigma.mp hxT
    have h1 := (mem_Ioc.mp (mem_filter.mp hw).1).2
    have h2 := (mem_filter.mp (mem_product.mp h).1).2
    omega
  have hf : Set.MapsTo f ↑T ↑(pairs X H A F ×ˢ range (A+1)) := by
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

def Qualifies (X H p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p < X ∧ X < q ∧
    H < X-p ∧ X-p ≤ 3*H ∧ q-X ≤ 2*H ∧
    ∃ w b : ℕ, _root_.PrimitiveWeird.Window X p q (X-p) (q-X) w b

namespace Sizes
variable (s : Sizes X H A)
include s

theorem pair_good {F : Finset ℕ} (h : (p,q) ∈ pairs X H A F) :
    Qualifies X H p q := by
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
  change q ≤ X+w at hql
  change X+w ≤ q+A at hqr
  have hA := s.width
  have hx := s.short
  have hh := s.h_pos
  have h₁ : X-p ≤ 3*H := by omega
  have h₂ : (X-p)-(q-X) ≤ 2*A := by omega
  have h₃ : 100*(((X-p)-(q-X))*(X-p)) ≤ X := by
    linarith only [Nat.mul_le_mul h₂ h₁, s.a1]
  have h₄ : 100*((X-p)*(X-p)*(X-p)) ≤ X*X := by
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) h₁, s.cubic]
  exact ⟨hpp,hqq,by omega,by omega,by omega,by omega,by omega,h₁,by omega,w,b,
    by omega,by omega,by omega,by omega,by omega,by omega,h₃,h₄,hlo,hhi⟩

theorem choice_lower (hk : Kernel A k) (ho : w ∈ offsets X H (bad X H A k)) :
    ((A:ℝ)+1)^2 ≤ 36*log (X:ℝ)^2*(choices X H A w).card := by
  classical
  obtain ⟨hw,h₁,h₂,_⟩ := mem_filter.mp ho
  have hr := mem_Ioc.mp hw
  have hh := s.short
  have hw0 : 0 ≤ log (X:ℝ) := (log_pos s.x).le
  have hp := box_lower hk hw0
    (show X-w ∈ centers X H from mem_Icc.mpr (by omega)) h₁
  have hq := box_lower hk hw0
    (show X+w ∈ centers X H from mem_Icc.mpr (by omega)) h₂
  have hw' := log_pos s.x
  rw [choices,card_product,Nat.cast_mul,sq]
  apply (mul_le_mul hp hq (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem pairs_lower (hk : Kernel A k) (hv : 100000*(∑ y ∈ centers X H,
    (fluct X H A k y)^2) ≤ (H:ℝ)) :
    (X:ℝ) ≤ 180000000*log (X:ℝ)^2*(pairs X H A (bad X H A k)).card := by
  let F := bad X H A k
  have hoff : (H:ℝ) ≤ 5000 * ((offsets X H F).card:ℝ) := by
    exact_mod_cast offsets_card s.h_pos s.short s.long s.a1 s.a2 (few_bad hv)
  have hsum : ((offsets X H F).card:ℝ)*((A:ℝ)+1)^2 ≤
      36*log (X:ℝ)^2 * ((pairs X H A F).card*((A:ℝ)+1)) := by
    calc
      _ = ∑ _ ∈ offsets X H F, ((A:ℝ)+1)^2 := by simp
      _ ≤ ∑ w ∈ offsets X H F, 36*log (X:ℝ)^2*(choices X H A w).card :=
        sum_le_sum fun _ h => s.choice_lower hk h
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast overlap_bound s.short A F
  have ha : (X:ℝ) ≤ 1000*(H:ℝ)*((A:ℝ)+1) := by exact_mod_cast s.a2.le
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < A+1)
  calc
    _ ≤ 1000*(H:ℝ)*((A:ℝ)+1)*((A:ℝ)+1) := by gcongr
    _ = 1000*H*((A:ℝ)+1)^2 := by ring
    _ ≤ 1000*(5000*((offsets X H F).card:ℝ))*((A:ℝ)+1)^2 := by gcongr
    _ = 5000000*(((offsets X H F).card:ℝ)*((A:ℝ)+1)^2) := by ring
    _ ≤ 5000000*(36*log (X:ℝ)^2 * ((pairs X H A F).card*((A:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by unfold F; ring

theorem many_pairs (hk : Kernel A k)
    (hv : 100000*(∑ y ∈ centers X H, (fluct X H A k y)^2) ≤ (H:ℝ)) :
    ∃ S : Finset (ℕ × ℕ), (X:ℝ) ≤ 180000000 * log (X:ℝ)^2 * S.card ∧
      ∀ x ∈ S, Qualifies X H x.1 x.2 :=
  ⟨_,s.pairs_lower hk hv,fun _ h => s.pair_good h⟩

end Sizes


end Abundance
end Erdos470.Elementary.Transfer
end
