import Order.ChartFan
import Order.ChartNode

/-! Labels in an interior chart. The cyclic shift is measured from the
first spoke of the given physical fan at each site. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {i : Fin b.free}

abbrev AtRoot (p : Period) (b : Record) (y : b.Space) (l u : ℝ) (i : Fin b.free) :=
  DiscChart (p.lift (points (b.placed p y))) (y i) l u

structure DiscFrame (c : AtRoot p b y l u i) (f : Fans b p y l) where
  node : Lattice → Fin b.free
  period : Lattice → Lattice
  angle : Lattice → Fin 6
  origin : node 0 = i
  place : ∀ v, ‖pt v‖ ≤ 3/5*u →
    c.atIndex v = p.wrap (y (node v)) + p.shift (period v)
  star : ∀ v, ‖pt v‖ ≤ 3/5*u → ∀ k,
    c.atIndex (v+eu (angle v+k)) = (f (node v)).v k + p.shift (period v)

variable {c : AtRoot p b y l u i} {f : Fans b p y l}

theorem chart_origin (hl : 0 < l) (hu : 0 < u) (c : AtRoot p b y l u i) :
    c.atIndex 0 = y i := by
  apply c.at_root
  have m : y i ∈ lifted b p y := by
    have h := Root.vertex_shift b p y (Sum.inr i) 0
    simpa [Record.pos,Period.shift,triPoint_zero] using h
  exact ⟨m,Metric.mem_closedBall_self (by positivity)⟩

theorem disc_frame (hl : 0 < l) (hu : 10 ≤ u) (c : AtRoot p b y l u i)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (deep : i ∉ shallow p b y (5*u*l))
    (f : Fans b p y l) (labels : Fans.Labels (b := b) (p := p) (y := y))
    (small : ∀ j, (f j).tolerance ≤ 1/100) :
    Nonempty (DiscFrame c f) := by
  have np : Nonempty (Fin b.free) := ⟨i⟩
  choose! node per placed near using fun v hv => chart_node c f hl hu fixed deep (v := v) hv
  have zero : node 0 = i := by
    have e := placed 0 (by simp [pt,triPoint_zero]; linarith)
    rw [chart_origin hl (by linarith) c] at e
    obtain ⟨s,hs⟩ := (wrap_spec p (y i)).2
    apply labels.sep _ _ (s-per 0)
    rw [show p.shift (s-per 0) = p.shift s - p.shift (per 0) by
      simp only [Period.shift,← triPoint_sub,map_sub]]
    linear_combination (norm := abel) hs - e
  have fan (v : Lattice) (hv : ‖pt v‖ ≤ 3/5*u) :
      ∃ a, ∀ k, c.atIndex (v+eu (a+k)) = (f (node v)).v k + p.shift (per v) := by
    obtain ⟨m,e⟩ := c.image (a := v) (show ‖pt v‖ ≤ 9/10*u by linarith)
    rw [placed v hv] at m e
    obtain ⟨a,ha⟩ := chart_fan c f hl _ _ m e (small _) (near v hv)
    refine ⟨a,fun k => ?_⟩
    rw [← ha]
    exact c.retrieve (near v hv k)
  choose! angle he using fan
  exact ⟨⟨node,per,angle,zero,placed,he⟩⟩

namespace DiscFrame
variable (g : DiscFrame c f)

def directed (v : Lattice) (k : Fin 6) : Spoke b := (g.node v,k-g.angle v)

lemma step (v : Lattice) (hv : ‖pt v‖ ≤ 3/5*u) (k : Fin 6) :
    f.step (g.directed v k) = c.atIndex (v+eu k) - c.atIndex v := by
  have e := g.star v hv (k-g.angle v)
  rw [add_sub_cancel] at e
  rw [e,g.place v hv,add_sub_add_right_eq_sub]
  rfl

lemma against (v : Lattice) (hv : ‖pt v‖ ≤ 3/5*u) (k : Fin 6)
    (next : ‖pt (v+eu k)‖ ≤ 3/5*u) :
    f.Opposite (g.directed v k) (g.directed (v+eu k) (k+3)) := by
  constructor
  · rw [g.step _ next,g.step _ hv,Rec.Fibre.opposite,add_neg_cancel_right,neg_sub]
  have e := g.star v hv (k-g.angle v)
  rw [add_sub_cancel,g.place _ next] at e
  refine ⟨g.period (v+eu k)-g.period v,?_⟩
  simp only [directed,Period.shift,← triPoint_sub,map_sub] at e ⊢
  linear_combination (norm := abel) -e

lemma advance (labels : Fans.Labels (b := b) (p := p) (y := y))
    (v : Lattice) (hv : ‖pt v‖ ≤ 3/5*u) (k d : Fin 6)
    (next : ‖pt (v+eu k)‖ ≤ 3/5*u) :
    f.continueAt labels d (g.directed v k) = g.directed (v+eu k) (k+d) := by
  change ((f.back (g.directed v k)).1,(f.back (g.directed v k)).2 + (3+d)) = _
  rw [f.back_eq labels (g.against v hv k next)]
  refine Prod.ext rfl ?_
  simp only [directed]
  omega

end DiscFrame
end Orient.Vib
