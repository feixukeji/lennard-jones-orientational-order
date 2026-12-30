import Order.JetLabels
import Order.StableCompletion

/-! On a fixed neighbourhood at most one tracked chart can contribute.
The reference chart need not itself have positive cutoff weight. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {C A M : Cloud} {F : Patch} {o : Bool} {u : Map} {δ : ℝ}

def termJets (a : Params) (U : Correction) (j d : ℕ) (p : Period) :=
  let r := run a U
  ∀ (z : Plane) (C A : Cloud) (f : r.labels j C) (o : Bool) (F : Patch),
    let I := extend (patch (a.R j) o)
    F ∈ completions a j p (z,C,f.val) A o →
    (∀ i ∈ I, ‖F i-z‖ ≤ 40*K₀ a*a.R j) →
    ∀ M, C ⊆ M → ∀ X : Cloud,
      RelativeCut X (a.R j) d (fun u =>
        chartTerm a r.spacing j p (moved r j p z C f.val (mobile M u))
          (Run.move p (mobile M u) A) o (carry p I (mobile M u) F))

lemma mobile_id (M : Cloud) : mobile M id = id := funext fun _ => by simp [mobile]

lemma mobile_all (h : C ⊆ M) (u : Map) : Run.move p (mobile M u) C = Run.move p u C := by
  exact Finset.image_congr fun x hx => Prod.ext
    (congrArg p.wrap (ite_eq_left (Finset.mem_image_of_mem _ (h hx)))) rfl

lemma mobile_channel (r : Run) (s : C ⊆ M) (f : r.labels j C) (p : Period) (z : Plane) (u : Map) :
    moved r j p z C f.val (mobile M u) = moved r j p z C f.val u := by
  refine Prod.ext rfl (Prod.ext (mobile_all s u) ?_)
  funext i
  by_cases hi : i ∈ r.band j
  · obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
    simp only [moved,ite_eq_left hi,e,mobile,ite_eq_left (Finset.mem_image_of_mem Prod.fst (s hx))]
  simp [moved,hi]

lemma mobile_interior (m : Bool) (hη : 0 < a.η) (sep : separated p a.η (C ∪ A))
    (dis : Disjoint C A) (dom : ∀ x ∈ A, x.1 ∈ p.domain) (u : Map) :
    Run.move p (mobile (if m then C ∪ A else C) u) A = localMove p u m A := by
  cases m
  · refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
    intro x hx
    have n : x.1 ∉ C.image Prod.fst := by
      intro h
      obtain ⟨b,hb,e⟩ := Finset.mem_image.mp h
      exact distinct_sites hη sep dis hb hx e
    exact Prod.ext (show p.wrap (mobile C u x.1) = x.1 by
      rw [mobile,ite_eq_right n,wrap_id (dom _ hx)]) rfl
  exact mobile_all Finset.subset_union_right u

lemma termJets.nonneg (jets : termJets a U j d p) (f : (run a U).labels j C)
    (ok : F ∈ completions a j p (z,C,f.val) A o)
    (near : ∀ i ∈ extend (patch (a.R j) o), ‖F i-z‖ ≤ 40*K₀ a*a.R j) :
    0 ≤ chartTerm a (run a U).spacing j p (z,C,f.val) A o F := by
  let I := extend (patch (a.R j) o)
  have same : carry p I id F = F := by
    funext i
    by_cases m : i ∈ I
    · rw [carry,ite_eq_left m,liftMotion_id]
    exact (ite_eq_right m).trans (ok.2.2.2.2.2.2.2.2.1 _ m).symm
  have dom := completion_dom ok
  have t := (jets z C A f o F ok near C (Finset.Subset.refl _) C).1.1
  dsimp only at t
  rw [mobile_id,moved_self (fun _ hx => dom _ (Finset.mem_union_left _ hx)) z f,
    move_id (fun _ hx => dom _ (Finset.mem_union_right _ hx)),same] at t
  exact t

lemma track_neighbourhood (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∃ δ : ℝ, 0 < δ ∧
    ∀ z C A, (∀ x ∈ C ∪ A, x.1 ∈ p.domain) → separated p a.η (C ∪ A) →
    ∀ f : (run a U).labels j C, ∀ o (u : Map), admissibleMove p (C ∪ A) a.η δ u →
      let r := run a U
      let I := extend (patch (a.R j) o)
      ∀ F, live a r.spacing j p (moved r j p z C f.val u) (Run.move p u A) o F →
        (∀ i ∈ I, ‖F i-z‖ ≤ 40*K₀ a*a.R j) ∧
        ∃ G, tracked a U j p z C A f.val o δ G ∧ carry p I u G = F := by
  filter_upwards [stable_completion w,wider_scale w] with a stable sc
  intro num v cold U j sp p hp
  obtain ⟨ε,pos,transfer⟩ := stable num v cold U j sp p hp
  have ht := v.2.2.2.2.2.2.1
  let δ := min (a.τ/8) (ε/2)
  have dp : 0 < δ := by unfold δ; positivity
  have t : δ+δ ≤ a.τ/4 := by linarith [show δ ≤ a.τ/8 from min_le_left ..]
  have small : δ+δ ≤ ε := by linarith [show δ ≤ ε/2 from min_le_right ..]
  have hr : 1 ≤ (a.R j:ℝ) := le_trans (by linarith [num.big,num.cold]) (radius_ge num j)
  refine ⟨δ,dp,?_⟩
  intro z C A dom sep f o u move r I F on
  obtain ⟨bound,take⟩ := transfer z (Run.move p u C) (Run.move p u A)
    (relabel r j p f.val u) o F on
  refine ⟨fun i m => (bound i m).trans (by have := K_large a; gcongr; norm_num),
    track_live sc ht v.2.2.1 (spacing_range v sp le_rfl) hr dp t dom sep f move on bound ?_⟩
  intro g hg
  rw [show Run.move p u (C ∪ A) = Run.move p u C ∪ Run.move p u A from Finset.image_union ..] at hg
  exact take g (fun x m => (hg.2.2 x m).trans small) hg.2.1 hg.1

set_option maxHeartbeats 800000 in
theorem weight_of_terms (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ d, termJets a U j d p → weightJets a U j d p := by
  filter_upwards [track_neighbourhood w,broad_scale w] with a tr sc
  intro num valid cold U j sp p hp d jets
  obtain ⟨δ,hδ,all⟩ := tr num valid cold U j sp p hp
  have hr : 1 ≤ (a.R j:ℝ) := le_trans (by linarith [num.big,num.cold]) (radius_ge num j)
  have ht := valid.2.2.2.2.2.2.1
  have hη := valid.2.2.1
  let r := run a U
  intro z C A sep dis dom f o m X
  let M := if m then C ∪ A else C
  have sub : C ⊆ M := by unfold M; split; exact Finset.subset_union_left; exact Finset.Subset.refl _
  let I := extend (patch (a.R j) o)
  let g := fun u => weight a r.spacing j p (moved r j p z C f.val u) (Run.move p u A) o
  have eq : (fun u => weight a r.spacing j p (moved r j p z C f.val u)
      (localMove p u m A) o) = g ∘ mobile M := by
    funext u
    exact congrArg₂ (fun ν B => weight a r.spacing j p ν B o)
      (mobile_channel r sub f p z u).symm
      (mobile_interior m hη sep dis (fun _ h => dom _ (Finset.mem_union_right _ h)) u).symm
  change RelativeCut X (a.R j) d (fun u => weight a r.spacing j p (moved r j p z C f.val u)
    (localMove p u m A) o)
  rw [eq]
  have near := (mobile_limit M).eventually (near_move hη sep hδ)
  by_cases ex : ∃ G, tracked a U j p z C A f.val o δ G
  case neg =>
    refine (fixed_cut X hr d (left_mem_Icc.mpr zero_le_one)).congr ?_
    filter_upwards [near] with u hu
    refine le_antisymm (le_max_left _ _) (le_of_not_gt fun pos => ?_)
    obtain ⟨F,hF⟩ := live_exists pos
    obtain ⟨G,t,_⟩ := (all z C A dom sep f o _ hu F hF).2
    exact ex ⟨G,t⟩
  obtain ⟨G,candidate⟩ := ex
  refine (jets z C A f o G candidate.1.1 candidate.2.1 M sub X).congr ?_
  filter_upwards [near] with u hu
  let v := mobile M u
  let H := carry p I v G
  let ν := moved r j p z C f.val v
  let B := Run.move p v A
  have ok : H ∈ completions a j p ν B o := candidate.2.2 v hu
  have only (F) (hf : live a r.spacing j p ν B o F) : H = F := by
    obtain ⟨G',other,e⟩ := (all z C A dom sep f o v hu F hf).2
    have match' : G = G' := broad_unique sc ht (Nat.cast_pos.mp (zero_lt_one.trans_le hr))
      candidate.1 other.1 rfl rfl rfl
    exact (congrArg (carry p I v) match').trans e
  have nn : 0 ≤ chartTerm a r.spacing j p ν B o H := by
    by_cases on : chartTerm a r.spacing j p ν B o H = 0
    · exact on.ge
    let f' : r.labels j (Run.move p v C) := ⟨_,label_ready (hu.1.sub Finset.subset_union_left) f⟩
    exact jets.nonneg (z := z) (F := H) (A := B) (o := o) f' ok
      (all z C A dom sep f o v hu H ⟨ok,on⟩).1
  change chartTerm a r.spacing j p ν B o H = weight a r.spacing j p ν B o
  rw [weight_eq,tsum_eq_single (⟨H,ok⟩ : completions a j p ν B o)]
  · exact (max_eq_right nn).symm
  exact fun F ne => Classical.byContradiction fun e =>
    ne (Subtype.ext (only F.val ⟨F.property,e⟩).symm)

end Orient.Swap.Jet
