import Orient.Thin.Plane

/-! Subset convolution on a finite set of labels. Division by the
moment sequence removes components disjoint from the pins. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Orient.Thin.Cluster

variable {ι : Type*} [DecidableEq ι]

lemma split_sum (B : Finset ι) (F : Finset ι → Finset ι → ℝ) :
    (∑ C ∈ B.powerset, ∑ D ∈ C.powerset, F C D) =
      ∑ D ∈ B.powerset, ∑ E ∈ (B \ D).powerset, F (D ∪ E) D := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun c _ => ⟨c.2,c.1 \ c.2⟩) (fun d _ => ⟨d.1 ∪ d.2,d.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C,D⟩ h
    simp only [mem_sigma,mem_powerset] at *
    exact ⟨h.2.trans h.1,sdiff_subset_sdiff h.1 (Subset.refl _)⟩
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_powerset] at *
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset),subset_union_left⟩
  · rintro ⟨C,D⟩ h
    simp only [mem_sigma,mem_powerset] at h
    simp only [union_sdiff_of_subset h.2]
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_powerset] at h
    have he : (D ∪ E) \ D = E :=
      union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right h.2)
    simp only [he]
  · rintro ⟨C,D⟩ h
    simp only [mem_sigma,mem_powerset] at h
    simp only [union_sdiff_of_subset h.2]

def conv (f g : Finset ι → ℝ) (B : Finset ι) :=
  ∑ C ∈ B.powerset, f C * g (B \ C)

lemma conv_assoc (f g h : Finset ι → ℝ) : conv (conv f g) h = conv f (conv g h) := by
  funext B
  simp only [conv,sum_mul,mul_sum]
  rw [split_sum]
  refine sum_congr rfl fun D _ => sum_congr rfl fun E he => ?_
  have e : (D ∪ E) \ D = E :=
    union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right (mem_powerset.mp he))
  rw [e,sdiff_sdiff_left,mul_assoc]; rfl

lemma conv_comm (f g : Finset ι → ℝ) : conv f g = conv g f := by
  funext B
  have h (S : Finset ι) (hs : S ∈ B.powerset) : B \ (B \ S) = S :=
    (sdiff_sdiff_self_left B S).trans (inter_eq_right.mpr (mem_powerset.mp hs))
  refine sum_bij' (fun C _ => B \ C) (fun D _ => B \ D)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    h h fun C hc => ?_
  rw [h C hc,mul_comm]

def unitSeq (B : Finset ι) : ℝ := if B = ∅ then 1 else 0

lemma conv_unit (f : Finset ι → ℝ) : conv f unitSeq = f := by
  rw [conv_comm]
  funext B
  simp [conv,unitSeq,ite_mul]

def invSeq (f : Finset ι → ℝ) (B : Finset ι) : ℝ :=
  unitSeq B - ∑ C ∈ (B.powerset.erase B).attach, invSeq f C.val * f (B \ C.val)
termination_by B.card
decreasing_by
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp C.2).2,(mem_erase.mp C.2).1⟩

lemma invSeq_eq (f : Finset ι → ℝ) (B : Finset ι) :
    invSeq f B = unitSeq B - ∑ C ∈ B.powerset.erase B, invSeq f C * f (B \ C) := by
  rw [invSeq,← sum_attach (B.powerset.erase B)]

lemma conv_inv {f : Finset ι → ℝ} (h : f ∅ = 1) : conv f (invSeq f) = unitSeq := by
  rw [conv_comm]
  funext B
  rw [conv,← sum_erase_add _ _ (mem_powerset_self B),Finset.sdiff_self,h,mul_one]
  exact add_eq_of_eq_sub' (invSeq_eq f B)

def quotient (f g : Finset ι → ℝ) := conv f (invSeq g)

lemma restore (f : Finset ι → ℝ) {g : Finset ι → ℝ} (h : g ∅ = 1) :
    conv (quotient f g) g = f := by
  rw [quotient,conv_assoc,conv_comm (invSeq g),conv_inv h,conv_unit]

def rooted (f : Finset ι → ℝ) (a : ι) :=
  quotient (fun B => f (insert a B)) f

lemma rooted_eq {f : Finset ι → ℝ} (h : f ∅ = 1) (a : ι) (B : Finset ι) :
    f (insert a B) = ∑ C ∈ B.powerset, rooted f a C * f (B \ C) :=
  (congrFun (restore (fun C => f (insert a C)) h) B).symm

lemma invSeq_limit {f : ℕ → Finset ι → ℝ} {g : Finset ι → ℝ} {B : Finset ι}
    (h : ∀ C ⊆ B, Tendsto (fun n => f n C) atTop (𝓝 (g C))) :
    Tendsto (fun n => invSeq (f n) B) atTop (𝓝 (invSeq g B)) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    simp only [invSeq_eq (B := B)]
    refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun C hc => ?_)
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    have hs := mem_powerset.mp hc
    exact (ih C (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
      (fun D hd => h D (hd.trans hs))).mul (h _ sdiff_subset)

lemma rooted_limit {f : ℕ → Finset ι → ℝ} {g : Finset ι → ℝ} {B : Finset ι} {a : ι}
    (h : ∀ C ⊆ insert a B, Tendsto (fun n => f n C) atTop (𝓝 (g C))) :
    Tendsto (fun n => rooted (f n) a B) atTop (𝓝 (rooted g a B)) := by
  refine tendsto_finsetSum _ fun C hc => ?_
  exact (h _ (insert_subset_insert _ (mem_powerset.mp hc))).mul
    (invSeq_limit fun D hd => h _ (hd.trans (sdiff_subset.trans (subset_insert _ _))))

end Orient.Thin.Cluster
