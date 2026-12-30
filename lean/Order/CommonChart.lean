import Order.WalkLabels
import Order.ShellAnchor
import Order.ShellSeed
import Order.LeafStart
import Order.ShellTuning

/-! Construct the annular labels using the sample and a single
conditional mean of low strain. Every further conditioning uses these
same labels, including the orientation of the leaf gradient. -/
noncomputable section
open LJ LJ.Local Finset Real MeasureTheory Filter
open scoped Classical
namespace Orient.Rec
open Concrete Code

set_option maxHeartbeats 800000 in
theorem common_chart {r : Run} {i j : ℕ} {p : Period} {X : Cloud} {c : Plane}
    {N : ℕ → Finset Plane} {B : Book} {C : ℝ}
    (hc : 0 < C) (rig : Fibre.Mesh.DiscreteRigidity C)
    (ct : Fibre.Context r j B) (hr : LargeR r.a) (hx : r.admissible j p X)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (mem : (i,c) ∈ allRings r j p X N) (dense : ¬vacant r j p X (i,c))
    (size : 1000*Code.threshold r.a ≤ (r.a.R i:ℝ))
    (wide : 10^8 ≤ r.a.cz*r.a.R i) (acc : 10^8*r.a.ε ≤ r.a.cz)
    (small : r.a.cz ≤ r.spacing j) (ha : r.a.analytic ≤ 1/1000)
    (cover : Vib.TightCoverage (r.a.tol j)) :
    let γ := precision r.a
    let b := B.encode γ j p X
    ∀ μ, OnPiece B r γ j p b μ →
      let E := bandError r j p (b.placed p (∫ z, z ∂μ)) (i,c)
      10^18*(√(576*C)*√E) ≤ r.a.cz → commonChart r j p X i c := by
  intro γ b μ onP E prec
  let R := r.a.R i
  let l := r.spacing j
  let z := ∫ y, y ∂μ
  let F := moved p b z
  let e := √(576*C)*√E
  have ep : 0 ≤ e := by unfold e; positivity
  have big := large_walk hr i
  have eps : 0 ≤ r.a.ε := ct.ready.valid.2.2.2.2.2.2.2.2.1.le
  have hl := spacing_pos hx
  have hij := (in_rings.mp mem).1
  have le := (old_spacing ct.ready hij hl).2.2.1
  have pin0 : c ∈ fixed r j p X := centre_fixed hx net mem
  have pin : c ∈ b.K := by unfold b; rw [ct.enc]; exact pin0
  have dom := fixed_domain hx pin0
  have src := ct.disc γ p X hx
  have : IsProbabilityMeasure μ := onP.1
  have rel : b.rel p r.a.ε b.lift z := Record.rel_mean onP.2.1 (onP.2.2.mono (ct.relative γ p X hx))
  have drift := pin_drift ct.ready.valid hx src rel pin
  obtain ⟨Q,q,w,lo,hi,atLo,atHi,seed⟩ := leaf_start ct hr hx net mem dense size
  let s := fineSide (side (r.a.M j) Q)
  let Y := fun x => forward r j p Q X (Fibre.origin r j p X Q+x)+p.shift w
  have ss : s ≤ walkRadius R := (fine_scale ct q lo hi).2
  have m : Y 0 ∈ support p X := seed.mem 0 (Fibre.zero_mem _)
  change 1.6*(R*l) ≤ ‖Y 0-c‖ at atLo
  change ‖Y 0-c‖ ≤ 2.4*(R*l) at atHi
  have loc : alongBand R l c (Y 0) := by
    constructor <;> linarith only [atLo,atHi,norm_nonneg (Y 0-c)]
  obtain ⟨U,eq,disc⟩ := shell_disc ct.ready hr hx net mem cover m loc
  obtain ⟨P,chart,frame⟩ := disc.rebase hl 0 ss seed eq
  have base : P 0 = Y 0 := by simpa only [zero_add] using frame 0 (Fibre.zero_mem _)
  rw [← base] at loc atLo atHi
  obtain ⟨θ,fit⟩ := shell_fit hc rig ct.ready hr hx hij src rel ha pin dom chart loc
  obtain ⟨v,hv,t,center,g,first⟩ := shell_seed big hl le ep eps acc prec small drift
    atLo atHi chart fit
  let W := fun x => P (x-v)
  have place : alongBand R l c (W v) := by unfold W; rwa [sub_self]
  have reach := shell_reach hc rig ct.ready hr hx net mem cover src rel ha pin dom
    small acc hv center g place prec first
  obtain ⟨A,sites,fans,inj,close,matchAt⟩ := walk_labels big hl le ep eps acc prec small drift reach
  obtain ⟨ring,locality⟩ := glued_ring ct.ready hr hx net mem sites fans
  have anchorA := shell_anchor big hl le small wide center close
  refine ⟨A,ring,anchorA,inj.mono (fun _ m => zone_walk big m),locality,Q,q,v,w,hv,lo,hi,?_⟩
  have u := matchAt v (walk_inner big hv (by simp [hex,rad]))
    (walk_inner big hv (by rw [add_sub_cancel_left]; simp [hex,rad])) W
    ⟨g,place,0,Nat.zero_le _,first⟩
  have root : A v = Y 0 := u.1.trans (by simpa only [W,sub_self] using base)
  have edge : A (v+(1,0)) = Y (1,0) := u.2.trans (by
    simpa only [W,add_sub_cancel_left,zero_add] using frame (1,0)
      (by rw [Fibre.in_ball]; simp [hex,rad]))
  exact glued_seed big hl hv ss seed (fun x m => (sites x m).1) fans root edge

end Orient.Rec
