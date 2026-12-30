import Order.ShellPrediction

/-! Continue a chart from its oriented seed along a bounded walk. The
sites at which new discs are requested are located by the previous
chart and the same reference motion. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete Code

def reachesSite (R : ℕ) (l e : ℝ) (c : Plane) (S : Set Plane) (F : Plane → Plane)
    (T : Patch) (v : Lattice) (P : Patch) :=
  LocalChart S l (walkRadius R) v P ∧ alongBand R l c (P v) ∧
    ∃ k ≤ 320000, follows R l e F T k v P

lemma pin_drift {r : Run} {i : ℕ} {p : Period} {X : Cloud} {B : Book} {γ : ℝ}
    {b : Record} {z : b.Space} {c : Plane}
    (v : r.a.Valid) (hx : r.admissible i p X)
    (src : Discrete r i B γ p X b) (rel : b.rel p r.a.ε b.lift z) (pin : c ∈ b.K) :
    ∀ y ∈ support p X, ‖moved p b z y-y‖ ≤ r.a.ε*‖y-c‖ := by
  have hc : c ∈ support p X := by
    rw [← Fibre.same_support src.placed,← Record.range_copies]
    rw [src.pins] at pin
    obtain ⟨k,_,rfl⟩ := mem_image.mp pin
    exact ⟨(.inl k,0),by simp [Record.copies,Record.pos,p.wrap_eq (src.domain k)]⟩
  intro y hy
  have m := (Fibre.moves src v hx rel).2 y hy c hc
  rwa [Fibre.moved_fixed src v hx pin z,sub_sub_sub_cancel_right] at m

theorem shell_reach {r : Run} {i j : ℕ} {c t : Plane} {p : Period} {X : Cloud}
    {N : ℕ → Finset Plane} {B : Book} {b : Record} {γ C α : ℝ} {z : b.Space}
    {v : Lattice} {P : Patch} (hc : 0 < C) (rig : Fibre.Mesh.DiscreteRigidity C)
    (D : Fibre.Ready r j) (hr : LargeR r.a) (hx : r.admissible j p X)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (mem : (i,c) ∈ allRings r j p X N) (cover : Vib.TightCoverage (r.a.tol j))
    (src : Discrete r j B γ p X b) (rel : b.rel p r.a.ε b.lift z)
    (ha : r.a.analytic ≤ 1/1000) (pin : c ∈ b.K) (dom : c ∈ p.domain)
    (small : r.a.cz ≤ r.spacing j) (acc : 10^8*r.a.ε ≤ r.a.cz)
    (start : readZone (r.a.R i) v) (loc : ‖t-c‖ ≤ 2*r.spacing j)
    (chart : LocalChart (support p X) (r.spacing j) (walkRadius (r.a.R i)) v P)
    (atV : alongBand (r.a.R i) (r.spacing j) c (P v)) :
    let R := r.a.R i
    let T := idealMotion t α (r.spacing j)
    let F := moved p b z
    let e := √(576*C)*√(bandError r j p (b.placed p z) (i,c))
    10^18*e ≤ r.a.cz → follows R (r.spacing j) e F T 0 v P →
    ∀ w, walkZone R w → ∃ W, reachesSite R (r.spacing j) e c (support p X) F T w W := by
  intro R T F e prec first w zone
  have big : 1000000 ≤ R := large_walk hr i
  have hn := (walk_bounds big).1
  have hl := spacing_pos hx
  have hij := (in_rings.mp mem).1
  have le := (old_spacing D hij hl).2.2.1
  have ep : 0 ≤ e := by unfold e; positivity
  have eps : 0 ≤ r.a.ε := D.valid.2.2.2.2.2.2.2.2.1.le
  let A (x : Lattice) (k : ℕ) :=
    ∃ W, LocalChart (support p X) (r.spacing j) (walkRadius R) x W ∧
      alongBand R (r.spacing j) c (W x) ∧ follows R (r.spacing j) e F T k x W
  have init : A v 0 := ⟨P,chart,atV,first⟩
  have step (x y : Lattice) (k : ℕ) (hk : k < 8*40000)
      (a : walkZone R x) (b' : walkZone R y) (jump : rad (y-x) ≤ walkRadius R/4)
      (h : A x k) : A y (k+1) := by
    obtain ⟨U,u,localU,track⟩ := h
    have near := sample_error big hl le ep eps acc prec (pin_drift D.valid hx src rel pin)
      hk.le a u localU track (show rad (y-x) ≤ walkRadius R by omega)
    have localY := sample_band big hl small loc b' near
    have my := (u.facts hn hl (w := y) (grid_mem.mpr (by omega))).1
    obtain ⟨Y,ey,disc⟩ := shell_disc D hr hx net mem cover my localY
    obtain ⟨W,g,same⟩ := u.extend_step hl hn jump disc ey
    have place : alongBand R (r.spacing j) c (W y) := by
      rw [same y (by simp [grid_mem,rad])]
      exact localY
    obtain ⟨φ,fit⟩ := shell_fit hc rig D hr hx hij src rel ha pin dom g place
    exact ⟨W,g,place,walk_extend big hl ep a jump track same fit⟩
  have inside : walkZone R v := walk_inner big start (by simp [hex,rad])
  have span : 2*(7*R+2) ≤ 40000*(walkRadius R/4) := by
    unfold walkRadius
    omega
  obtain ⟨k,hk,W,g,place,track⟩ := short_walk (by omega) span inside zone A init step
  exact ⟨W,g,place,k,hk,track⟩

end Orient.Rec
