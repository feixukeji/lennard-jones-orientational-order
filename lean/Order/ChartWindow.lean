import Order.WindowDisplacement
import Order.FineFibre
import Order.MeanComparison
import Order.WindowFailure

noncomputable section
open LJ LJ.Local Real Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

def joinsLeaf (r : Run) (j : ℕ) (p : Period) (X : Cloud) (P : Patch)
    (Q : Cell) (v w : Lattice) :=
  ∀ x ∈ Concrete.ball (2*fineSide (side (r.a.M j) Q)),
    P (v+x) = forward r j p Q X (Fibre.origin r j p X Q+x) + p.shift w

lemma grad_patch_eq {s : ℕ} {P W : Patch} {v u : Lattice} {t : Plane}
    (same : ∀ x ∈ Concrete.ball (2*s), P (v+x) = W (u+x)+t) :
    grad P s v = grad W s u := by
  unfold grad
  apply congrArg
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have r := mem_range.mp hi
  have q := mem_range.mp hj
  let a : Lattice := (i,j)
  have mem : a ∈ Concrete.ball (2*s) := by
    simp only [Fibre.in_ball,a,hex,rad]; omega
  have x : a+(1,0) ∈ Concrete.ball (2*s) := by
    simp only [Fibre.in_ball,a,hex,rad,Prod.fst_add,Prod.snd_add]; omega
  have y : a+(0,1) ∈ Concrete.ball (2*s) := by
    simp only [Fibre.in_ball,a,hex,rad,Prod.fst_add,Prod.snd_add]; omega
  have z : a+(1,1) ∈ Concrete.ball (2*s) := by
    simp only [Fibre.in_ball,a,hex,rad,Prod.fst_add,Prod.snd_add]; omega
  change Concrete.cell P (v+a) = Concrete.cell W (u+a)
  simp only [Concrete.cell,add_assoc,same _ mem,same _ x,same _ y,same _ z,
    add_sub_add_right_eq_sub]

variable {r : Run} {i j : ℕ} {p : Period} {X : Cloud} {P : Patch} {Q : Cell}
  {B : Book} {v w : Lattice} {c : Plane}

lemma chart_gradient (ct : Fibre.Context r j B) (hx : r.admissible j p X)
    (q : Q ∈ vertices r j p X) (link : joinsLeaf r j p X P Q v w) :
    let b := B.encode (precision r.a) j p X
    let s := fineSide (side (r.a.M j) Q)
    ∀ μ, OnPiece B r (precision r.a) j p b μ →
      s * ‖(fine r j p X Q).1-(grad (movingPatch p b P (∫ x, x ∂μ)) s v).1‖ ≤ r.a.lam := by
  intro b s μ onP
  let y := ∫ x, x ∂μ
  have eq : grad (movingPatch p b P y) s v =
      grad (Fibre.current r j p X Q b y) s (Fibre.origin r j p X Q) := by
    apply grad_patch_eq (t := p.shift w)
    intro x m
    simp only [movingPatch,Fibre.current,Function.comp_apply,link _ m,Fibre.shift_moved]
  have hl : 0 < r.a.lam := ct.ready.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := Fibre.fine_fibre ct hx q (b := b) rfl (show 0 < precision r.a by
    unfold precision; positivity) μ onP
  have big := ct.ready.threshold.trans (Fibre.vertex_reg q).2
  have sz : (s:ℝ) ≤ side (r.a.M j) Q :=
    (Fibre.upper_side big).trans (by linarith only [big])
  rw [eq]
  have first (A T : Plane × Plane) : ‖A.1-T.1‖ ≤ ‖A-T‖ := le_max_left _ _
  exact (mul_le_mul sz (first _ _) (norm_nonneg _) (by linarith only [big])).trans
    (h.trans (by unfold precision; linarith only [hl]))

def commonChart (r : Run) (j : ℕ) (p : Period) (X : Cloud) (i : ℕ) (c : Plane) :=
  ∃ P, ringPatch r j p X i c P ∧ anchor r.a i c P ∧
    Set.InjOn P {x | ringZone (r.a.R i) x} ∧
    (∀ x, ringZone (r.a.R i) x → ‖P x-c‖ ≤ p.L/10) ∧
    ∃ Q ∈ vertices r j p X, ∃ v w, readZone (r.a.R i) v ∧
      (r.a.R i:ℝ) ≤ 100*side (r.a.M j) Q ∧ 10*side (r.a.M j) Q ≤ (r.a.R i:ℝ) ∧
      joinsLeaf r j p X P Q v w

lemma fine_scale (ct : Fibre.Context r j B) (q : Q ∈ vertices r j p X)
    (lo : (r.a.R i:ℝ) ≤ 100*side (r.a.M j) Q) (hi : 10*side (r.a.M j) Q ≤ (r.a.R i:ℝ)) :
    let s := fineSide (side (r.a.M j) Q)
    r.a.R i ≤ 1000000*s ∧ s ≤ r.a.R i/512 := by
  intro s
  have big := ct.ready.threshold.trans (Fibre.vertex_reg q).2
  have a : (r.a.R i:ℝ) ≤ 1000000*s := by
    linarith only [lo,Fibre.lower_side big,Nat.cast_nonneg (α := ℝ) s]
  have b : (s:ℝ)*512 ≤ r.a.R i := by
    linarith only [hi,Fibre.upper_side big,big]
  exact ⟨by exact_mod_cast a,(Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast b)⟩

theorem chart_estimate {C : ℝ} (hc : 0 < C) (rig : Fibre.Mesh.DiscreteRigidity C)
    (ct : Fibre.Context r j B) (hx : r.admissible j p X) (hij : i < j)
    (pin : c ∈ fixed r j p X) (big : 1024 ≤ r.a.R i) (ha : r.a.analytic ≤ 1/1000)
    (mp : ∀ k ∈ Icc 1 (12*Nat.clog 2 (r.a.R i)), 0 < mesh r.a (r.a.R i) k)
    (chart : commonChart r j p X i c) :
    let γ := precision r.a
    let b := B.encode γ j p X
    ∃ P, ringPatch r j p X i c P ∧ anchor r.a i c P ∧
      Set.InjOn P {x | ringZone (r.a.R i) x} ∧
    ∃ A : Finset Lattice, A.Nonempty ∧ ∃ θ, ∀ m ∈ windows r.a i, ∀ μ,
      OnPiece B r γ j p b μ →
      let y := ∫ z, z ∂μ
      let E := bandError r j p (b.placed p y) (i,c)
      ‖mean m.1 (residual p b P A θ (r.spacing i) y)‖ ≤
        readConstant C*(r.a.lam + (1+log (relativeSize (r.a.R i) m.2))*√E) := by
  intro γ b
  obtain ⟨P,ring,anch,inj,loc,Q,q,v,w,hv,lo,hi,link⟩ := chart
  obtain ⟨size,hs⟩ := fine_scale ct q lo hi
  have hl : 0 < r.a.lam := ct.ready.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have le := (old_spacing ct.ready hij (spacing_pos hx)).2.2.1
  obtain ⟨θ,hθ⟩ := window_displacement big mp hc rig (spacing_pos hx) le hl
    (ct.ready.spaced.2 i hij).2 hv size (hs.trans (by omega)) (fine r j p X Q).1
  refine ⟨P,ring,anch,inj,gridBox v (r.a.R i/8),grid_ne _ _,θ,?_⟩
  intro m hm μ onP
  have : IsProbabilityMeasure μ := onP.1
  have rel := Record.rel_mean onP.2.1 (onP.2.2.mono (ct.relative γ p X hx))
  have mem : c ∈ b.K := by unfold b; rw [ct.enc]; exact pin
  have energy := shell_window ct.ready hx big (ct.disc γ p X hx) rel ha mem (fixed_domain hx pin)
    ring inj loc
  exact hθ _ _ (band_nn ..) energy (chart_gradient ct hx q link μ onP) m hm

end Orient.Rec
