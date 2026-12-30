import Order.LocalHJetsMotion
import Order.LocalHJetsAverage
import Orient.Vib.Rank

/-! Fix the labels of the retention average, discarding particles whose
probability stays zero throughout a neighbourhood of the identity. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.LocalBound
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
  {C A : Cloud} {L : ℝ}

def nearby (p : Period) (z : Plane) (L : ℝ) (C : Cloud) :=
  C.filter fun i => ‖liftAt p z i.1-z‖ ≤ 2*L

def term (a : Params) (V : Correction) (R : ℕ) (p : Period) (z : Plane)
    (C A : Cloud) (moving : Bool) (B : Cloud) (u : Map) :=
  let y := affine p z C moving u
  convolve a V R z (B.image y) (A.image y)

private lemma up_move (p : Period) (z : Plane) (C : Cloud) (u : Map) :
    up p z (Run.move p u C) = C.image (rawLift p z u) := by
  rw [Run.move,up,Finset.image_image]
  rfl

private lemma inside_move (long : 2*L < p.L/8)
    (dom : ∀ i ∈ A, i.1 ∈ p.domain) (bounded : ∀ i ∈ A, ‖liftAt p z i.1-z‖ ≤ 2*L)
    (dis : Disjoint C A) (moving : Bool) :
    ∀ᶠ u in 𝓝 (id : Map),
      up p z (if moving then Run.move p u A else A) = A.image (affine p z C moving u) := by
  cases moving with
  | false =>
    refine .of_forall fun u => Finset.image_congr fun i hi => ?_
    have out : i ∉ C := fun g => Finset.disjoint_left.mp dis g hi
    simp [affine,out]
  | true =>
    have lifts : ∀ᶠ u in 𝓝 (id : Map), ∀ i ∈ A,
        liftAt p z (p.wrap (u i.1)) = liftAt p z i.1 + (u i.1-i.1) :=
      A.eventually_all.mpr fun i hi => near_lift long (dom i hi) (bounded i hi)
    filter_upwards [lifts] with u hu
    simp only [↓reduceIte,up_move]
    exact Finset.image_congr fun i hi => by simp [rawLift,affine,hu i hi]

lemma local_eq (V : ℕ → Correction) (long : 2*(3*K₀ a*a.R j) < p.L/8)
    (pos : 0 < 3*K₀ a*a.R j) (η : 0 < a.η) (hs : separated p a.η (C ∪ A))
    (dis : Disjoint C A) (dom : ∀ i ∈ C ∪ A, i.1 ∈ p.domain)
    (bounded : ∀ i ∈ A, ‖liftAt p z i.1-z‖ ≤ 2*(3*K₀ a*a.R j)) (moving : Bool) :
    let L := 3*K₀ a*a.R j
    (fun u => localH a V j p (z,Run.move p u C,0) (if moving then Run.move p u A else A))
      =ᶠ[𝓝 (id : Map)]
        mix (nearby p z L C) (retain p z L) (term a (V j) (a.R j) p z C A moving) := by
  intro L
  let T := nearby p z L C
  have sub : T ⊆ C := Finset.filter_subset _ _
  have sep : separated p a.η C := fun _ hi _ hj =>
    hs _ (Finset.mem_union_left _ hi) _ (Finset.mem_union_left _ hj)
  have lifts : ∀ᶠ u in 𝓝 (id : Map), ∀ i ∈ T,
      liftAt p z (p.wrap (u i.1)) = liftAt p z i.1 + (u i.1-i.1) :=
    T.eventually_all.mpr fun i hi => near_lift long
      (dom i (Finset.mem_union_left _ (sub hi))) (Finset.mem_filter.mp hi).2
  have off : ∀ᶠ u in 𝓝 (id : Map), ∀ i ∈ C, i ∉ T →
      cap L ‖liftAt p z (p.wrap (u i.1))-z‖ = 0 := by
    refine C.eventually_all.mpr fun i hi => ?_
    by_cases h : i ∈ T
    · exact .of_forall fun _ out => (out h).elim
    have b : 2*L < ‖liftAt p z i.1-z‖ :=
      lt_of_not_ge fun le => h (Finset.mem_filter.mpr ⟨hi,le⟩)
    exact (far_off long pos b).mono fun _ e _ => e
  filter_upwards [raw_inj η sep z,lifts,off,inside_move long
    (fun i hi => dom i (Finset.mem_union_right _ hi)) bounded dis moving] with u inj eq zero ins
  let P := fun i : Particle => cap L ‖i.1-z‖
  let y := affine p z C moving u
  let H := fun B => convolve a (V j) (a.R j) z B (A.image y)
  change average (up p z (Run.move p u C)) P
    (fun B => convolve a (V j) (a.R j) z B
      (up p z (if moving then Run.move p u A else A))) = _
  rw [ins,up_move]
  have rename : average (C.image (rawLift p z u)) P H =
      average C (P ∘ rawLift p z u) (fun B => H (B.image (rawLift p z u))) := by
    have e (B : Cloud) :
        @Finset.image Particle Particle (fun a b => Classical.propDecidable (a = b))
          (rawLift p z u) B = B.image (rawLift p z u) := by
      rw [Subsingleton.elim (α := DecidableEq Particle)
        (fun a b => Classical.propDecidable (a = b)) inferInstance]
    have rename' := Evo.Low.avg_image (rawLift p z u) inj P H
    convert rename' using 1
    · exact congrArg (fun S => average S P H) (e C).symm
    exact congrArg (average C (P ∘ rawLift p z u)) (funext fun B => congrArg H (e B).symm)
  refine rename.trans ((Evo.Low.avg_trim sub _ _ zero).trans ?_)
  refine (Evo.Low.avg_match T (q := fun i => retain p z L i u) ?_ _).trans ?_
  · intro i hi
    simp only [retain,eq i hi]
  apply Vib.average_congr
  intro B hb
  have image : B.image (rawLift p z u) = B.image y := by
    refine Finset.image_congr fun i hi => ?_
    simp [rawLift,y,affine,sub (hb hi),eq i (hb hi)]
  rw [image]
  rfl

end Orient.Swap.Jet.LocalBound
