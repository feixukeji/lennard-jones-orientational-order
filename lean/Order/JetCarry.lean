import Order.JetTrack

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
  {F G : Patch} {C A : Cloud} {o : Bool} {δ : ℝ} {u : Map}

lemma admissibleMove.at_site {Y : Cloud} {x : Plane} {η : ℝ} (h : admissibleMove p Y η δ u)
    (hx : x ∈ support p Y) : ‖liftMotion p u x-x‖ ≤ δ := by
  obtain ⟨b,hb,i,rfl⟩ := mem_iUnion₂.mp hx
  obtain ⟨w,hw,rfl⟩ := hb.1
  simp only [liftMotion,add_sub_cancel_left,add_comm (p.shift i),wrap_periodic,wrap_id hb.2]
  exact h.2.2 _ hw

lemma site_move_change {Y : Cloud} (h : Ready p Y u) (dom : ∀ b ∈ Y, b.1 ∈ p.domain)
    {I : Finset Lattice} (sites : ∀ i ∈ I, F i ∈ support p (Run.move p u Y)) (v : Map) :
    carry p I v (carry p I (rebase p Y u id) F) = carry p I (rebase p Y u v) F := by
  funext i
  by_cases hi : i ∈ I
  · simp only [carry,ite_eq_left hi]
    exact rebase_site h dom (sites i hi) v
  simp [carry,hi]

lemma carry_self {Y : Cloud} (h : Ready p Y u) (dom : ∀ b ∈ Y, b.1 ∈ p.domain)
    {I : Finset Lattice} (sites : ∀ i ∈ I, F i ∈ support p (Run.move p u Y))
    (off : ∀ i ∉ I, F i = 0) :
    carry p I u (carry p I (rebase p Y u id) F) = F := by
  rw [site_move_change h dom sites]
  have e : rebase p Y u u = id := rebase_self ..
  funext i
  by_cases m : i ∈ I
  · simp only [carry,ite_eq_left m,e,liftMotion_id]
  exact (ite_eq_right m).trans (off _ m).symm

def tracked (a : Params) (U : Correction) (j : ℕ) (p : Period) (z : Plane)
    (C A : Cloud) (f : Patch) (o : Bool) (δ : ℝ) (G : Patch) :=
  let r := run a U
  let I := extend (patch (a.R j) o)
  broad a j p (z,C,f) A o G ∧
    (∀ i ∈ I, ‖G i-z‖ ≤ 40*K₀ a*a.R j) ∧
    ∀ v, admissibleMove p (C ∪ A) a.η δ v →
      carry p I v G ∈ completions a j p (moved r j p z C f v) (Run.move p v A) o

set_option maxHeartbeats 900000 in
lemma track_live (sc : SpokeScale (wider a)) (ht : 0 < a.τ) (hη : 0 < a.η)
    (hl : (run a U).spacing j ∈ Ioc (0:ℝ) (K₀ a))
    (hr : 1 ≤ (a.R j:ℝ)) (d : 0 < δ) (eps : δ+δ ≤ a.τ/4)
    (dom : ∀ x ∈ C ∪ A, x.1 ∈ p.domain) (sep : separated p a.η (C ∪ A))
    (f : (run a U).labels j C)
    (move : admissibleMove p (C ∪ A) a.η δ u)
    (on : live a (run a U).spacing j p (moved (run a U) j p z C f.val u) (Run.move p u A) o F)
    (bound : ∀ i ∈ extend (patch (a.R j) o), ‖F i-z‖ ≤ 35*K₀ a*a.R j)
    (stable : ∀ v, admissibleMove p (Run.move p u (C ∪ A)) a.η (δ+δ) v →
      carry p (extend (patch (a.R j) o)) v F ∈ completions a j p
        (moved (run a U) j p z (Run.move p u C) (relabel (run a U) j p f.val u) v)
        (Run.move p v (Run.move p u A)) o) :
    let I := extend (patch (a.R j) o)
    ∃ G, tracked a U j p z C A f.val o δ G ∧ carry p I u G = F := by
  intro I
  let r := run a U
  let Y := C ∪ A
  let G := carry p I (rebase p Y u id) F
  have sites : ∀ i ∈ I, F i ∈ support p (Run.move p u Y) := by
    rw [show Run.move p u Y = Run.move p u C ∪ Run.move p u A from Finset.image_union ..]
    have on' : F ∈ completions a j p (z,Run.move p u C,relabel r j p f.val u) (Run.move p u A) o :=
      on.1
    have h := completion_sites on'
    exact h
  have back : admissibleMove p Y a.η δ id := (near_move hη sep d).self_of_nhds
  have trans (v : Map) (hv : admissibleMove p Y a.η δ v) :
      carry p I (rebase p Y u v) F ∈
        completions a j p (moved r j p z C f.val v) (Run.move p v A) o := by
    have t := stable _ (move.change hv)
    rw [moved_change move.1 Finset.subset_union_left z f,
      move_rebase move.1 Finset.subset_union_right] at t
    exact t
  have ok : G ∈ completions a j p (z,C,f.val) A o := by
    have t := trans id back
    rw [moved_self (fun _ h => dom _ (Finset.mem_union_left _ h)) z f,
      move_id fun _ h => dom _ (Finset.mem_union_right _ h)] at t
    exact t
  have small (i) (m : i ∈ I) : ‖G i-F i‖ ≤ δ+δ := by
    rw [show G i = liftMotion p (rebase p Y u id) (F i) from ite_eq_left m]
    exact (move.change back).at_site (sites _ m)
  refine ⟨G,⟨broad_perturb ht (on.faces sc ht hl) ok (fun i m => (small i m).trans eps),
    ?_,?_⟩,carry_self move.1 dom sites on.1.2.2.2.2.2.2.2.2.1⟩
  · intro i m
    have t : 2*a.τ ≤ 1/50 := sc.1
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F i) _).trans ?_
    linarith only [bound i m,small i m,eps,t,one_le_mul_of_one_le_of_one_le (K_large a) hr]
  intro v hv
  unfold G
  rw [site_move_change move.1 dom sites]
  exact trans v hv

end Orient.Swap.Jet
