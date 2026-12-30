import Order.FlowExponentDefs
import Orient.Swap.Retain

/-! The two changed sets are packed separately; they may occupy the same
physical positions. Only the retained labels must avoid the new cloud. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Flow.Exponent
open Concrete Thin

variable {r : Run} {j k : ℕ} {p : Period} {z : Plane} {x : Args k}
  {σ : Fin k → Bits} {I J : Finset (Fin k)} {A : Cloud} {l : List (Op k)}

structure Scale (r : Run) (j : ℕ) (p : Period) : Prop where
  eta : 0 < r.a.η
  base : 1 ≤ r.B₀ j
  radius : 1 ≤ (r.a.R j:ℝ)
  long : 48*K₀ r.a*r.a.R j ≤ p.L

lemma Scale.kr (s : Scale r j p) : 0 < K₀ r.a * r.a.R j :=
  mul_pos (one_pos.trans_le (Swap.K_large _)) (one_pos.trans_le s.radius)

lemma Scale.close (s : Scale r j p) (hz : z ∈ p.domain) {y : Plane}
    (near : sepDist p y z ≤ nearRadius r.a j) :
    Swap.Close p (p.wrap y) (2*nearRadius r.a j) z := by
  have d : sepDist p z (p.wrap y) = sepDist p y z := by
    rw [p.sep_symm,← p.sep_wrap y z,p.wrap_eq hz]
  have pos : 0 < nearRadius r.a j := by unfold nearRadius; linarith [s.kr]
  obtain ⟨v,hv⟩ := p.sep_approx (show sepDist p z (p.wrap y) < 2*nearRadius r.a j by
    rw [d]; linarith)
  exact ⟨v,by rw [add_sub_right_comm]; exact hv.le⟩

private lemma packed (s : Scale r j p) (sep : separated p r.a.η A)
    (near : ∀ a ∈ A, sepDist p a.1 z ≤ 2*K₀ r.a*r.a.R j) :
    (A.card:ℝ) ≤ packing r.a * (r.a.R j:ℝ)^2 := by
  let R := 3*K₀ r.a*r.a.R j
  have pos : 0 < R := by unfold R; linarith [s.kr]
  have d (a) (ha : a ∈ A) : ‖liftAt p z a.1-z‖ ≤ R := by
    obtain ⟨v,hv⟩ := p.sep_approx (show sepDist p a.1 z < R by
      unfold R; linarith [s.kr,near a ha])
    have le : ‖a.1+p.shift v-z‖ ≤ R := by rw [add_sub_right_comm]; exact hv.le
    rw [Swap.centered v (le.trans (show R ≤ p.L/8 by unfold R; linarith [s.long,s.kr]))]
    exact le
  refine (packing_disc s.eta pos sep d).trans ?_
  have η := s.eta
  rw [packing,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [add_mul,one_mul,show 4*R/(r.a.η/2) = 12*K₀ r.a/(r.a.η/2)*r.a.R j by unfold R; ring]
  exact add_le_add le_rfl s.radius

lemma counts (s : Scale r j p) (hz : z ∈ p.domain) (hx : x ∈ SectorSpace.domain r p k)
    (reg : regional r j p z x σ I J A) :
    (A.card:ℝ) + ((I \ J).card:ℝ) ≤ 2 * packing r.a * (r.a.R j:ℝ)^2 := by
  obtain ⟨_,old,new,_,sep,_⟩ := reg
  have an := packed s (A := A) (fun a ha b hb =>
    sep a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)) new
  have sp : separated p r.a.η (sites p σ x (I \ J)) := by
    simpa only [Finset.union_empty] using
      (Restrict.old_sep (σ := σ) (I := I \ J) (p := p) (η := r.a.η) hx)
  have prior := packed s (z := z) sp (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    change sepDist p (p.wrap (x i)) z ≤ _
    have e := p.sep_wrap (x i) z
    rw [p.wrap_eq hz] at e
    exact e.trans_le (old i hi))
  have inj : Function.Injective (fun i => (p.wrap (x i),σ i)) :=
    fun _ _ e => SectorPartials.distinct s.eta hx (congrArg Prod.fst e)
  rw [sites,Finset.card_image_of_injective _ inj] at prior
  linarith only [an,prior]

lemma far_move (s : Scale r j p) (hi : l.length ≤ 7)
    (far : ∀ o ∈ l, outer r j p z x o.1) {y : Plane}
    (near : sepDist p y z ≤ 2*K₀ r.a*r.a.R j) :
    flowTree p (y::positions x l) ≤ FlowTree.loss * flowTree p (z::positions x l) := by
  refine FlowTree.move_root (by simpa [positions]) ?_
  intro a ha
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
  have h := far o ho
  unfold outer nearRadius at h
  linarith only [near,s.kr,h]

lemma far_ne (s : Scale r j p) (far : ∀ o ∈ l, outer r j p z x o.1)
    {i : Fin k} (near : sepDist p (x i) z ≤ 2*K₀ r.a*r.a.R j) :
    ∀ o ∈ l, o.1 ≠ i := by
  intro o ho e
  have h := far o ho
  unfold outer nearRadius at h
  rw [e] at h
  linarith only [near,s.kr,h]

end Orient.Evo.Flow.Exponent
