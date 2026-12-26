module

public import Weird470.BrunSpec

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

def supported (P : Finset ℕ) (u : Coeff) (M : ℕ) :=
  ∀ S ⊆ P, u S ≠ 0 → rad S ≤ M

structure Pack (P : Finset ℕ) (z L : ℕ) (A : ℝ) (u v : Coeff) : Prop where
  bracket : Bracket P u v
  sizeU : ∀ S ⊆ P, |u S| ≤ 1
  sizeV : ∀ S ⊆ P, |v S| ≤ (z:ℝ)
  supU : supported P u (z^(4*L+6))
  supV : supported P v (z^(4*L+6))
  tiny : small P v A L
  specU : regular P u

lemma primeSet_primesLE (z : ℕ) : primeSet z.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2

lemma supported.join {M N : ℕ} (h : Disjoint P Q)
    (hu : supported P u M) (hv : supported Q v N) :
    supported (P ∪ Q) (tensor P Q u v) (M*N) := by
  intro S hs hn
  have ha : u (S ∩ P) ≠ 0 := fun he => hn (by simp [tensor,he])
  have hb : v (S ∩ Q) ≠ 0 := fun he => hn (by simp [tensor,he])
  have he : rad S = rad (S ∩ P) * rad (S ∩ Q) := by
    rw [← rad_union (disjoint_parts h S),split_parts hs]
  rw [he]
  exact Nat.mul_le_mul (hu _ inter_subset_right ha) (hv _ inter_subset_right hb)

lemma supported.raise {M N : ℕ} (hu : supported P u M) (hm : M ≤ N) :
    supported P u N := fun a h h' => (hu a h h').trans hm

lemma supported.add {M : ℕ} (hu : supported P u M) (hv : supported P v M) :
    supported P (fun S => u S + v S) M := by
  intro S hs hn
  by_cases h : u S = 0
  · exact hv _ hs (fun he => hn (by simp [he,h]))
  · exact hu _ hs h

lemma high_support (hz : 2 ≤ z) (L : ℕ) :
    supported (highBlock z) (trunc (2*L)) (z^(2*L+1)) ∧
    supported (highBlock z) (slice (2*L+1)) (z^(2*L+1)) := by
  have hs (S : Finset ℕ) (h : S ⊆ highBlock z) (hc : S.card ≤ 2*L+1) :
      rad S ≤ z^(2*L+1) := by
    refine (prod_le_pow_card S (fun i => i) z (fun p hp =>
      (Nat.mem_primesLE.mp (mem_sdiff.mp (h hp)).1).1)).trans ?_
    exact Nat.pow_le_pow_right (by omega) hc
  constructor
  · intro S h h'
    apply hs _ h
    unfold trunc at h'
    split at h'
    · omega
    · contradiction
  · intro S h h'
    apply hs _ h
    unfold slice at h'
    split at h' <;> simp_all

lemma support_product (z L : ℕ) :
    z^(2*L+1) * z.sqrt^(4*(L+1)+6) ≤ z^(4*L+6) := by
  rw [show 4*(L+1)+6 = 2*(2*L+5) by omega,pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show z.sqrt^2 ≤ z by rw [sq]; exact Nat.sqrt_le z)
    (2*L+5))).trans
  rw [← pow_add,show 2*L+1+(2*L+5) = 4*L+6 by omega]

lemma bound_defect {n : ℕ} (h : n+1 ≤ z)
    (hu : ∀ S ⊆ P, |u S| ≤ 1) (hv : ∀ S ⊆ P, |v S| ≤ 1)
    (hu' : ∀ S ⊆ Q, |u₁ S| ≤ 1) (hv' : ∀ S ⊆ Q, |v₁ S| ≤ (n:ℝ))
    (S : Finset ℕ) : |defect P Q u v u₁ v₁ S| ≤ (z:ℝ) := by
  unfold defect tensor
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul (hv _ inter_subset_right) (hu' _ inter_subset_right)
    (abs_nonneg _) zero_le_one) (mul_le_mul (hu _ inter_subset_right)
    (hv' _ inter_subset_right) (abs_nonneg _) zero_le_one)).trans
  rw [one_mul,one_mul,add_comm]
  exact_mod_cast h

lemma extend_pack (hz : 2 ≤ z) (hA : 1 ≤ A) (hL : 40+16*exp A ≤ L)
    (b : Pack z.sqrt.primesLE z.sqrt (L+1) A u v) :
    ∃ u v, Pack z.primesLE z L A u v := by
  have he : highBlock z ∪ z.sqrt.primesLE = z.primesLE := by
    apply sdiff_union_of_subset
    intro p hp
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨ha.trans (Nat.sqrt_le_self _),hb⟩
  have hd : Disjoint (highBlock z) z.sqrt.primesLE := sdiff_disjoint
  have hpr := high_primes z
  have hc := controlled_high hz
  have ht := basic (highBlock z) L
  have hf := regular_block hpr hc ht (fun _ _ => trunc_bound _ _)
  obtain ⟨hs,hv⟩ := high_support hz L
  rw [← he]
  refine ⟨_,_,ht.join b.bracket hd,?_,?_,(hs.join hd b.supU).raise (support_product _ _),
    ((hv.join hd b.supU).add (hs.join hd b.supV)).raise (support_product _ _),
    small.join hpr (primeSet_primesLE _) hd ht b.bracket hA
      (tight_slice hpr hc hA hL) b.tiny, hf.join hd b.specU
      (hpr.nonneg.trans (ht.bounds hpr).1)⟩
  · intro S _
    unfold tensor
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (trunc_bound _ _)).trans (b.sizeU _ inter_subset_right)
  · intro S _
    exact bound_defect (Nat.sqrt_lt_self hz)
      (fun _ _ => trunc_bound _ _) (fun _ _ => slice_bound _ _) b.sizeU b.sizeV S

lemma initial_pack (A : ℝ) (L : ℕ) : ∃ u v, Pack (∅ : Finset ℕ) 1 L A u v := by
  have hp : primeSet ∅ := by simp [primeSet]
  have hc : controlled ∅ := by norm_num [controlled]
  refine ⟨_,_,basic ∅ L,(fun _ _ => trunc_bound _ _),?_,?_,?_,?_,
    regular_block hp hc (basic ∅ L) (fun _ _ => trunc_bound _ _)⟩
  · intro S _
    simpa only [Nat.cast_one] using slice_bound (2*L+1) S
  · intro S h _
    simp [show S = ∅ by simpa using h,rad]
  · intro S h _
    simp [show S = ∅ by simpa using h,rad]
  · simpa [small,mean,density,aim,ev,slice] using (level_pos A L).le

theorem pack (hz : 1 ≤ z) (hA : 1 ≤ A) (hL : 40+16*exp A ≤ L) :
    ∃ u v, Pack z.primesLE z L A u v := by
  induction z using Nat.strong_induction_on generalizing L with
  | h z ih =>
    by_cases hz' : z = 1
    · subst z
      have he : Nat.primesLE 1 = ∅ := by
        ext p
        simp only [Nat.mem_primesLE,notMem_empty,iff_false]
        exact fun h => (not_lt.mpr h.1) h.2.one_lt
      rw [he]
      exact initial_pack A L
    have h2 : 2 ≤ z := by omega
    have hs : 1 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
    obtain ⟨u,v,b⟩ := ih z.sqrt (Nat.sqrt_lt_self h2) hs
      (L:=L+1) (by push_cast; linarith)
    exact extend_pack h2 hA hL b


end Brun
end Erdos470.Elementary
end
