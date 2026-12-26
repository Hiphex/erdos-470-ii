module

public import Weird470.SieveTarget
public import Weird470.Mertens
public import Weird470.RoughFactors
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

abbrev Coeff := Finset ℕ → ℝ

def ev (P : Finset ℕ) (c : Coeff) (x : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, c S * ∏ p ∈ S, x p

def aim (P : Finset ℕ) (x : ℕ → ℝ) : ℝ := ∏ p ∈ P, (1-x p)

def trunc (k : ℕ) (S : Finset ℕ) : ℝ :=
  if S.card ≤ k then (-1:ℝ)^S.card else 0

def slice (k : ℕ) (S : Finset ℕ) : ℝ :=
  if S.card = k then 1 else 0

def reach (P : Finset ℕ) (x : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1

variable {u v : Coeff} {k : ℕ}

lemma ev_nonneg (hx : reach P x) (hu : ∀ S, 0 ≤ u S) :
    0 ≤ ev P u x := by
  apply sum_nonneg
  intro S hS
  exact mul_nonneg (hu S) (prod_nonneg fun p hp => (hx p (mem_powerset.mp hS hp)).1)

lemma aim_nonneg (hx : reach P x) : 0 ≤ aim P x :=
  prod_nonneg (fun p hp => sub_nonneg.mpr (hx p hp).2)

lemma ev_insert (hp : p ∉ P) (u : Coeff) (x : ℕ → ℝ) :
    ev (insert p P) u x = ev P u x + x p * ev P (fun S => u (insert p S)) x := by
  unfold ev
  rw [sum_powerset_insert hp,mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  rw [prod_insert (fun h => hp (mem_powerset.mp hS h))]
  ring

lemma ev_next (hp : p ∉ P) (x : ℕ → ℝ) (k : ℕ) :
    ev (insert p P) (trunc (k+1)) x = ev P (trunc (k+1)) x - x p * ev P (trunc k) x := by
  rw [ev_insert hp, sub_eq_add_neg, ← mul_neg]
  congr 2
  unfold ev
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro S hS
  have hn : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  simp only [trunc,card_insert_of_notMem hn, Nat.add_le_add_iff_right,pow_succ]
  split <;> ring

lemma ev_slice (hp : p ∉ P) (x : ℕ → ℝ) (k : ℕ) :
    ev (insert p P) (slice (k+1)) x = ev P (slice (k+1)) x + x p * ev P (slice k) x := by
  rw [ev_insert hp]
  congr 2
  apply sum_congr rfl
  intro S hS
  have hn : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  simp [slice,card_insert_of_notMem hn]

lemma ev_zero (P : Finset ℕ) (x : ℕ → ℝ) :
    ev P (trunc 0) x = 1 ∧ ev P (slice 0) x = 1 := by
  simp [ev,trunc,slice,ite_mul]

theorem alternating (hx : reach P x) (k : ℕ) :
    0 ≤ (-1:ℝ)^k * (ev P (trunc k) x - aim P x) ∧
    (-1:ℝ)^k * (ev P (trunc k) x - aim P x) ≤ ev P (slice (k+1)) x := by
  induction P using Finset.induction_on generalizing k with
  | empty => simp [ev,aim,trunc,slice]
  | @insert p P hp ih =>
    have h₁ := hx p (mem_insert_self _ _)
    have h₂ : reach P x := fun q hq => hx q (mem_insert_of_mem hq)
    have he : aim (insert p P) x = (1-x p)*aim P x := prod_insert hp
    rw [he,ev_slice hp]
    cases k with
    | zero =>
      have ih0 := ih h₂ 0
      rw [(ev_zero _ _).1,(ev_zero _ _).2,pow_zero,one_mul]
      rw [(ev_zero _ _).1,pow_zero,one_mul] at ih0
      constructor
      · linarith only [ih0.1,mul_nonneg h₁.1 (aim_nonneg h₂)]
      · linarith only [ih0.2,mul_nonneg h₁.1 ih0.1]
    | succ k =>
      rw [ev_next hp]
      obtain ⟨hl,hu⟩ := ih h₂ k
      obtain ⟨hl',hu'⟩ := ih h₂ (k+1)
      have heq : (-1:ℝ)^(k+1) * (ev P (trunc (k+1)) x - x p * ev P (trunc k) x -
          (1-x p)*aim P x) =
          (-1:ℝ)^(k+1)*(ev P (trunc (k+1)) x - aim P x) +
          x p*((-1:ℝ)^k*(ev P (trunc k) x - aim P x)) := by ring
      rw [heq]
      exact ⟨add_nonneg hl' (mul_nonneg h₁.1 hl),
        add_le_add hu' (mul_le_mul_of_nonneg_left hu h₁.1)⟩

structure Bracket (P : Finset ℕ) (u v : Coeff) : Prop where
  encloses : ∀ x, reach P x → aim P x ≤ ev P u x ∧ ev P u x - aim P x ≤ ev P v x

theorem basic (P : Finset ℕ) (L : ℕ) : Bracket P (trunc (2*L)) (slice (2*L+1)) := by
  constructor
  intro x hx
  have h := alternating hx (2*L)
  rw [pow_mul,neg_sq,one_pow,one_pow,one_mul,sub_nonneg] at h
  exact h

lemma disjoint_parts (h : Disjoint P Q) (S : Finset ℕ) :
    Disjoint (S ∩ P) (S ∩ Q) :=
  h.mono (inter_subset_right) (inter_subset_right)

lemma split_parts (hs : S ⊆ P ∪ Q) :
    S ∩ P ∪ S ∩ Q = S := by rw [← inter_union_distrib_left, inter_eq_left.mpr hs]

lemma parts_union (h : Disjoint P Q) (hS : S ⊆ P) (hT : T ⊆ Q) :
    ((S ∪ T) ∩ P,(S ∪ T) ∩ Q) = (S,T) := by
  have h₁ : T ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hT)
  have h₂ : S ∩ Q = ∅ := disjoint_iff_inter_eq_empty.mp (h.mono_left hS)
  rw [union_inter_distrib_right,union_inter_distrib_right,
    inter_eq_left.mpr hS,h₁,h₂,inter_eq_left.mpr hT,union_empty,empty_union]

theorem sum_subsets (h : Disjoint P Q) (f : Finset ℕ → ℝ) :
    ∑ S ∈ (P ∪ Q).powerset, f S =
      ∑ I ∈ P.powerset, ∑ J ∈ Q.powerset, f (I ∪ J) := by
  rw [← sum_product' P.powerset Q.powerset (fun I J => f (I ∪ J))]
  symm
  refine sum_bij (fun ij _ => ij.1 ∪ ij.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨I,J⟩ hij
    simp only [mem_product,mem_powerset] at hij ⊢
    exact union_subset_union hij.1 hij.2
  · rintro ⟨I,J⟩ hij ⟨K,D⟩ hkd he
    simp only [mem_product,mem_powerset] at hij hkd
    change I ∪ J = K ∪ D at he
    rw [← parts_union h hij.1 hij.2,he,parts_union h hkd.1 hkd.2]
  · intro S hS
    exact ⟨(S ∩ P, S ∩ Q),
      mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,
      split_parts (mem_powerset.mp hS)⟩

def tensor (P Q : Finset ℕ) (u v : Coeff) : Coeff :=
  fun S => u (S ∩ P) * v (S ∩ Q)

lemma tensor_union (h : Disjoint P Q) (hS : S ⊆ P) (hT : T ⊆ Q) (u v : Coeff) :
    tensor P Q u v (S ∪ T) = u S * v T := by
  have h₁ : T ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hT)
  have h₂ : S ∩ Q = ∅ := disjoint_iff_inter_eq_empty.mp (h.mono_left hS)
  rw [tensor,union_inter_distrib_right,union_inter_distrib_right,
    inter_eq_left.mpr hS,h₁,h₂,inter_eq_left.mpr hT,union_empty,empty_union]

lemma ev_tensor (h : Disjoint P Q) (x : ℕ → ℝ) (u v : Coeff) :
    ev (P ∪ Q) (tensor P Q u v) x = ev P u x * ev Q v x := by
  unfold ev
  rw [sum_subsets h, sum_mul]
  apply sum_congr rfl
  intro I hI
  rw [mul_sum]
  apply sum_congr rfl
  intro J hJ
  have hi := mem_powerset.mp hI
  have hj := mem_powerset.mp hJ
  rw [tensor_union h hi hj,prod_union (h.mono hi hj)]
  ring

def defect (P Q : Finset ℕ) (u v u' v' : Coeff) : Coeff :=
  fun S => tensor P Q v u' S + tensor P Q u v' S

lemma ev_defect (h : Disjoint P Q) (x : ℕ → ℝ) (u v u' v' : Coeff) :
    ev (P ∪ Q) (defect P Q u v u' v') x =
      ev P v x * ev Q u' x + ev P u x * ev Q v' x := by
  rw [← ev_tensor h,← ev_tensor h]
  simp only [ev,defect,add_mul,sum_add_distrib]

theorem Bracket.join {u' v' : Coeff} (hu : Bracket P u v) (hv : Bracket Q u' v')
    (h : Disjoint P Q) :
    Bracket (P ∪ Q) (tensor P Q u u') (defect P Q u v u' v') := by
  constructor
  intro y hy
  have hp : reach P y := fun p ht => hy p (mem_union_left _ ht)
  have hq : reach Q y := fun p ht => hy p (mem_union_right _ ht)
  obtain ⟨hu₁,hu₂⟩ := hu.encloses y hp
  obtain ⟨hv₁,hv₂⟩ := hv.encloses y hq
  have ha := aim_nonneg hp
  have hb := aim_nonneg hq
  have h0 := ha.trans hu₁
  have h1 := hb.trans hv₁
  have hf : aim (P ∪ Q) y = aim P y * aim Q y := prod_union h
  rw [hf,ev_tensor h,ev_defect h]
  refine ⟨mul_le_mul hu₁ hv₁ hb h0, ?_⟩
  calc
    _ = (ev P u y - aim P y)*ev Q u' y + aim P y*(ev Q u' y-aim Q y) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hu₂ h1)
      (mul_le_mul hu₁ hv₂ (sub_nonneg.mpr hv₁) h0)

end Brun
end Erdos470.Elementary
end
