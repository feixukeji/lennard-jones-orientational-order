import Orient.Thin.Tensor

noncomputable section
open Finset
open scoped Classical
namespace Orient.Thin.Cluster

variable {ι κ α : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype α] [Nonempty α]

-- Split the rooted expansion according to which factor contains the second pin.
omit [Fintype ι] in
private lemma rooted_insert {f : Finset ι → ℝ} (hf : f ∅ = 1) (a i : ι)
    {B : Finset ι} (hi : i ∉ B) :
    quotient (fun C => f (insert a (insert i C))) f B =
      conv (rooted f a) (rooted f i) B + rooted f a (insert i B) := by
  let d := fun C => rooted f a (insert i C)
  have hd : conv (conv d f) (invSeq f) = d := by rw [conv_assoc,conv_inv hf,conv_unit]
  change conv (fun C => f (insert a (insert i C))) (invSeq f) B =
    conv (rooted f a) (conv (fun C => f (insert i C)) (invSeq f)) B + d B
  rw [← conv_assoc,← hd]
  simp only [conv,← sum_add_distrib]
  refine sum_congr rfl fun C hc => ?_
  have hn := notMem_mono (mem_powerset.mp hc) hi
  rw [← add_mul,rooted_eq hf a,sum_powerset_insert hn]
  refine congrArg (· * _) (congrArg₂ (· + ·) (sum_congr rfl fun D hD => ?_)
    (sum_congr rfl fun D _ => ?_))
  · rw [insert_sdiff_of_notMem _ (notMem_mono (mem_powerset.mp hD) hn)]
  · rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem (notMem_mono sdiff_subset hn)]

private lemma rooted_change_root {f : Finset ι → ℝ} (hf : f ∅ = 1) (a i : ι) :
    rooted f a (univ.erase a) = rooted f i (univ.erase i) := by
  by_cases h : a = i
  · subst i; rfl
  have ha := rooted_insert hf a i (notMem_erase i (univ.erase a))
  have hi := rooted_insert hf i a (notMem_erase a (univ.erase i))
  rw [insert_erase (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)] at ha
  rw [insert_erase (mem_erase.mpr ⟨h,mem_univ _⟩),erase_right_comm,conv_comm] at hi
  simp_rw [insert_comm a i] at ha
  exact add_left_cancel (ha.symm.trans hi)

omit [Fintype ι] in
private lemma invSeq_away {f f' : Finset ι → ℝ} {i : ι}
    (he : ∀ C, i ∉ C → f' C = f C) (C : Finset ι) (hi : i ∉ C) :
    invSeq f' C = invSeq f C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rw [invSeq_eq f',invSeq_eq f]
    refine congrArg (unitSeq C - ·) (sum_congr rfl fun D hd => ?_)
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have hs := mem_powerset.mp hd
    rw [ih D (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩) (notMem_mono hs hi),
      he _ (notMem_mono sdiff_subset hi)]

-- Index by the argument of the inverse: only subsets disjoint from A survive.
private lemma rooted_pin_diff {f f' : Finset ι → ℝ} {A : Finset ι} {i : ι} {t : ℝ}
    (hi : i ∈ A) (he : ∀ C, f' C = if A ⊆ C then t * f C else f C) :
    rooted f' i (univ.erase i) - rooted f i (univ.erase i) =
      (t-1) * quotient (fun C => f (A ∪ C)) f (univ \ A) := by
  have off (C : Finset ι) (hn : i ∉ C) : f' C = f C :=
    (he C).trans (ite_eq_right (fun h => hn (h hi)))
  have e : (univ \ A).powerset = (univ.erase i).powerset.filter (fun C => A ⊆ univ \ C) := by
    ext C
    simp only [mem_filter,mem_powerset,subset_sdiff,subset_erase,subset_univ,true_and]
    exact ⟨fun h => ⟨disjoint_right.mp h hi,h.symm⟩,fun h => h.2.symm⟩
  unfold rooted quotient
  rw [conv_comm _ (invSeq f'),conv_comm _ (invSeq f),conv_comm (fun C => f (A ∪ C)),
    conv,conv,conv,← sum_sub_distrib,mul_sum,e,sum_filter]
  refine sum_congr rfl fun C hc => ?_
  have hn := notMem_mono (mem_powerset.mp hc) (notMem_erase i univ)
  rw [invSeq_away off C hn,← insert_sdiff_of_notMem _ hn,insert_erase (mem_univ i),he]
  split
  next h =>
    rw [sdiff_right_comm _ A C,union_sdiff_of_subset h]
    ring
  · exact sub_self _

theorem two_pin_change {H : Finset ι → ℝ} {g K : ι → ι → ℝ} {c : ℝ}
    {S : ι → Set κ} (hs : Stable univ H g c) (hK : ∀ i j, 0 ≤ K i j)
    (hl : ∀ i j, i ≠ j → Link (S i) (S j) (g i j) (K i j))
    (F : ι → (κ → α) → ℝ) (b : ι → ℝ) (hF : ∀ i, Reads (S i) (F i))
    (hb : ∀ i, 0 < b i) (hf : ∀ i u, |F i u| ≤ b i)
    (a i j : ι) (t : ℝ) :
    let A := ({i,j} : Finset ι)
    let H' := fun C => if A ⊆ C then t * H C else H C
    |rooted (moment H' F) a (univ.erase a) - rooted (moment H F) a (univ.erase a)| ≤
      |t-1| * ((∏ u, b u) * (c^Fintype.card ι * forestSum K A (univ \ A))) := by
  intro A H'
  have hi : i ∈ A := mem_insert_self _ _
  have h0 : H' ∅ = 1 := (ite_eq_right (fun h : A ⊆ ∅ => notMem_empty i (h hi))).trans hs.empty
  let G := fun r u => F r u / b r
  have hg (r) : Reads (S r) (G r) := fun u v e => congrArg (· / b r) (hF r u v e)
  have h1 (r u) : |G r u| ≤ 1 := by
    unfold G
    rw [abs_div,abs_of_pos (hb r)]
    exact (div_le_one (hb r)).mpr (hf r u)
  have norm (W : Finset ι → ℝ) (hw : W ∅ = 1) :
      rooted (moment W F) a (univ.erase a) = (∏ r, b r) * rooted (moment W G) i (univ.erase i) := by
    have hm : moment W G ∅ = 1 := by simp [moment_apply,hw]
    have es : moment W F = scale b (moment W G) := by
      funext C
      rw [scale,moment_apply,moment_apply,mul_left_comm]
      refine congrArg (W C * ·) ?_
      rw [mul_expect]
      refine expect_congr rfl fun u _ => ?_
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun r _ => (mul_div_cancel₀ (F r u) (hb r).ne').symm
    rw [es,scale_rooted b hm (mem_univ a),rooted_change_root hm a i]
  have he (C) : moment H' G C = if A ⊆ C then t * moment H G C else moment H G C := by
    simp only [moment_apply,H',ite_mul,mul_assoc]
  let p := fun u => ∏ r ∈ A, G r u
  have hd : Disjoint A (univ \ A) := disjoint_sdiff_self_right
  have ep : quotient (fun C => moment H G (A ∪ C)) (moment H G) (univ \ A) =
      connected H G A p (univ \ A) := by
    refine sum_congr rfl fun C hc => congrArg (· * _) ?_
    simp only [moment_apply,pinned,p,prod_union (hd.mono_right (mem_powerset.mp hc))]
  have hp : Reads (marks S A) p := fun u v e =>
    prod_congr rfl fun r hr => hg r u v fun _ hx => e ⟨r,hr,hx⟩
  have hp1 (u) : |p u| ≤ 1 := by
    unfold p
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun r _ => h1 r u)
  have bound := connected_bound hs hK (fun r _ s _ => hl r s) hg h1 hd (subset_univ _) hp hp1
  rw [one_mul,← card_union_of_disjoint hd,union_sdiff_of_subset (subset_univ A),card_univ] at bound
  have hb' : 0 ≤ ∏ r, b r := prod_nonneg fun r _ => (hb r).le
  rw [norm H' h0,norm H hs.empty,← mul_sub,rooted_pin_diff hi he,ep,mul_left_comm _ (t-1),
    abs_mul,abs_mul,abs_of_nonneg hb']
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound hb') (abs_nonneg _)

end Orient.Thin.Cluster
