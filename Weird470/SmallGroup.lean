module

public import Weird470.SmallSplit

/-!
# Grouping and counting rough products

A product m appearing on the support has m < (z+1)^K. Each grouped
coefficient is therefore bounded by multiplicity K times the rough
indicator. This applies to either side independently.
-/

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}


lemma mult_pos (K : ℕ) : 0 < (multiplicity K : ℝ) := by
  unfold multiplicity
  positivity

lemma mult_one (K : ℕ) : 1 ≤ (multiplicity K : ℝ) := by
  have hp : 0 < multiplicity K := by unfold multiplicity; positivity
  exact_mod_cast hp

section Group
variable {α β : Type} {S : Finset α} {T : Finset β}

def countAt {γ : Type} [DecidableEq γ] (S : Finset α) (f : α → γ) (n : γ) : ℝ :=
  ((S.filter (fun u => f u = n)).card : ℝ)

lemma countAt_nonneg {γ : Type} [DecidableEq γ] (S : Finset α) (f : α → γ) (n : γ) :
    0 ≤ countAt S f n := by unfold countAt; positivity

lemma group_one {γ : Type} [DecidableEq γ]
    (S : Finset α) (f : α → γ) (D : Finset γ) (w : γ → ℝ)
    (h : ∀ u ∈ S, w (f u) ≠ 0 → f u ∈ D) :
    (∑ u ∈ S, w (f u)) = ∑ n ∈ D, countAt S f n * w n := by
  rw [← sum_subset (filter_subset (fun u => f u ∈ D) S)
    (fun u hu hh => by_contra (fun hn => hh (mem_filter.mpr ⟨hu,h u hu hn⟩))),
    ← sum_fiberwise_eq_sum_filter S D f]
  refine sum_congr rfl ?_
  intro n _
  rw [countAt,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun u hu => congrArg w (mem_filter.mp hu).2

lemma count_product (S : Finset α) (T : Finset β) (f : α → ℕ) (k : β → ℕ) (m n : ℕ) :
    countAt (S ×ˢ T) (fun p => (f p.1,k p.2)) (m,n) =
      countAt S f m * countAt T k n := by
  simp only [countAt,Prod.mk.injEq]
  rw [filter_product (s:=S) (t:=T) (fun u => f u = m) (fun v => k v = n),card_product,
    Nat.cast_mul]

lemma group_pair (S : Finset α) (T : Finset β) (f : α → ℕ) (k : β → ℕ)
    (hwin : Window X H g 192 L)
    (h : ∀ u ∈ S, ∀ v ∈ T, g (f u*k v) ≠ 0 → U < f u ∧ U < k v) :
    (∑ u ∈ S, ∑ v ∈ T, g (f u*k v)) =
      ∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H) with m*n ∈ Icc (X-H) (X+H),
        countAt S f m * countAt T k n * g (m*n) := by
  let D := Icc (U+1) (X+H)
  let fk : α × β → ℕ × ℕ := fun p => (f p.1,k p.2)
  have hh : ∀ p ∈ S ×ˢ T, g (f p.1*k p.2) ≠ 0 → fk p ∈ D ×ˢ D := by
    rintro ⟨u,v⟩ hp hn
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hm,hn'⟩ := h u hu v hv hn
    have ht := (mem_Icc.mp (hwin.support _ hn)).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_mul_of_pos_right _
      (by omega : 0 < k v)).trans ht⟩,mem_Icc.mpr ⟨hn',(Nat.le_mul_of_pos_left _
      (by omega : 0 < f u)).trans ht⟩⟩
  rw [← sum_product',group_one (S ×ˢ T) fk (D ×ˢ D) (fun p => g (p.1*p.2)) hh,sum_product]
  refine sum_congr rfl ?_
  intro m _
  simp only [fk,count_product]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro n hn hh'
  have he : g (m*n) = 0 :=
    by_contra fun hg => hh' (mem_filter.mpr ⟨hn,hwin.support _ hg⟩)
  rw [he,mul_zero]

lemma count_single {S : Finset ℕ} (hs : S ⊆ choices z N) (K n : ℕ) :
    countAt S id n ≤ (multiplicity K:ℝ)*rho z n := by
  by_cases hn : n ∈ S
  · have hr := (mem_choices.mp (hs hn)).2.2
    simpa [countAt,Finset.filter_eq',rho,hr,hn] using mult_one K
  · simpa [countAt,Finset.filter_eq',hn] using mul_nonneg (mult_pos K).le (rho_nonneg z n)

lemma count_tapes [Fintype α] [DecidableEq α] {A : Finset (α → ℕ)}
    (hs : A ⊆ tapes z N α) (hk : Fintype.card α ≤ K) {n : ℕ} (hn : n < (z+1)^K) :
    countAt A (fun v => ∏ j, v j) n ≤ (multiplicity K:ℝ)*rho z n := by
  by_cases hr : Rough z n
  · rw [rho,ite_eq_left hr,mul_one]
    exact Nat.cast_le.mpr (tape_fiber_bound hs hk hn)
  · have he : fiber A n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨ht,he⟩ := mem_filter.mp hv
      exact hr (he ▸ tape_rough (hs ht))
    change ((fiber A n).card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (mult_pos K).le (rho_nonneg z n)


def normalized (S : Finset α) (f : α → ℕ) (K D : ℕ) (n : ℕ) :=
  if n ≤ D then countAt S f n / multiplicity K else 0

lemma normalized_le {f : α → ℕ} {D : ℕ}
    (hs : ∀ n ≤ D, countAt S f n ≤ (multiplicity K:ℝ)*rho z n) (n : ℕ) :
    |normalized S f K D n| ≤ rho z n := by
  unfold normalized
  split
  · rename_i hn
    rw [abs_of_nonneg (div_nonneg (countAt_nonneg _ _ _) (mult_pos K).le),
      div_le_iff₀ (mult_pos K),mul_comm]
    exact hs n hn
  · rw [abs_zero]
    exact rho_nonneg _ _

lemma paired_le {f : α → ℕ} {k : β → ℕ} (hwin : Window X H g 192 L)
    (hb : WeightedBilinear X H U g (rho z) E)
    (hs : ∀ n ≤ X+H, countAt S f n ≤ (multiplicity K:ℝ)*rho z n)
    (ht : ∀ n ≤ X+H, countAt T k n ≤ (multiplicity K:ℝ)*rho z n)
    (h : ∀ u ∈ S, ∀ v ∈ T, g (f u*k v) ≠ 0 → U < f u ∧ U < k v) :
    |∑ u ∈ S, ∑ v ∈ T, g (f u*k v)| ≤ (multiplicity K:ℝ)^2*E := by
  rw [group_pair S T f k hwin h]
  have hB := hb _ _ (normalized_le hs) (normalized_le ht)
  apply le_trans _ (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  rw [← abs_of_nonneg (sq_nonneg (multiplicity K:ℝ)),← abs_mul]
  refine le_of_eq (congrArg abs ?_)
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro m hm
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro n hn
  rw [normalized,normalized,ite_eq_left (mem_Icc.mp hm).2,
    ite_eq_left (mem_Icc.mp (mem_filter.mp hn).1).2]
  have hp := mult_pos K
  field_simp


end Group


theorem large_le (i : Fin (k+1)) (hk : k < K) (hwin : Window X H g 192 L)
    (hb : WeightedBilinear X H U g (rho z) E)
    (hX : X+H < (z+1)^K) (hn : U*N < X-H) :
    |∑ u ∈ before z N U i, ∑ r ∈ choices z N with U < r, g ((∏ j, u j)*r)| ≤
      (multiplicity K:ℝ)^2*E := by
  refine paired_le (S:=before z N U i) (T:=(choices z N).filter (U < ·))
    (f:=fun v => ∏ j, v j) (k:=id) hwin hb ?_ ?_ ?_
  · exact fun n h => count_tapes (filter_subset _ _) (by simpa using hk.le) (h.trans_lt hX)
  · exact fun n _ => count_single (filter_subset _ _) K n
  · intro v _ r hr hg
    obtain ⟨hr',hu⟩ := mem_filter.mp hr
    refine ⟨?_,hu⟩
    by_contra! ht
    exact hn.not_ge ((mem_Icc.mp (hwin.support _ hg)).1.trans
      (Nat.mul_le_mul ht (mem_choices.mp hr').2.1))

theorem cross_le (i : Fin (k+1)) (hk : k < K) (hwin : Window X H g 192 L)
    (hb : WeightedBilinear X H U g (rho z) E) (hX : X+H < (z+1)^K) :
    |∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ U < trail v i,
        g (∏ j, v j)| ≤ (multiplicity K:ℝ)^2*E := by
  rw [cross_reindex]
  have hc (p : Fin (k+1) → Prop) [Fintype (Subtype p)] :
      Fintype.card (Subtype p) ≤ K :=
    (Fintype.card_subtype_le p).trans (by simpa using hk)
  refine paired_le (S:=leftTapes z U i) (T:=rightTapes z U i)
    (f:=fun x => ∏ j, x j) (k:=fun y => ∏ j, y j) hwin hb ?_ ?_ ?_
  · exact fun n h => count_tapes (filter_subset _ _) (hc _) (h.trans_lt hX)
  · exact fun n h => count_tapes (filter_subset _ _) (hc _) (h.trans_lt hX)
  · intro x hx y hy _
    have hh := (mem_filter.mp hx).2.1
    rw [front_lead] at hh
    exact ⟨hh,(mem_filter.mp hy).2⟩


end Small
end Erdos470.Elementary.Transfer
end
