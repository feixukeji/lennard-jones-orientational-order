import Order.NormalizerJets
import Order.CrossDecayGeometry
import Order.CrossDecayBounds

noncomputable section
open LJ Set Filter MeasureTheory Topology
open scoped Classical ENNReal
namespace Orient.Swap.Jet
open Concrete

theorem cross_decay {a : Params} {U : Correction} {j : ℕ} {p : Period}
    (v : a.Valid) (cold : a.Cold) (hi : (run a U).Input j) (hr : 0 < a.R j)
    (z : Plane) (C D A : Cloud) (f : Patch) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (u : Map) (sep : separated p a.η (Run.move p u C))
    (bad : ¬ (separated p a.η (Run.move p u C ∪ A) ∧ Disjoint (Run.move p u C) A))
    (o : Dir) :
    let r := run a U
    let g := integrand r j p z C f A
    let h := raw r j p z t C D f A
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s : ℝ in 𝓝 0,
      |g (line u o s)| ≤ K*s^4 ∧ |h (line u o s)| ≤ K*s^4 := by
  intro r g h
  let N := C.card + A.card + D.card
  let R (ν : Channel) (X : Cloud) := r.refill j p ν X * Real.exp (r.localH j p ν X)
  have rn (ν X) : 0 ≤ R ν X := mul_nonneg (le_max_left _ _) (Real.exp_pos _).le
  obtain ⟨H,hH,cross⟩ := CrossDecay.cross_bound (r := r) v.2.2.1 sep bad o
  obtain ⟨B,hB,gamma⟩ := CrossDecay.gamma_cross v cold U j p N
  obtain ⟨M,hM,refill⟩ := CrossDecay.refill_local v hi hr p N
  let L := (N:ℝ) ^ (extend (patch (a.R j) true)).card
  let E := Real.exp (Evo.Dyn.intensity r j p)
  have hκ : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have kb := mul_pos hκ cold.1
  have hL : 0 ≤ L := by unfold L; positivity
  have hE : 0 < E := Real.exp_pos _
  let P := a.κ*a.β*L*M*E
  refine ⟨max M P * (B*H),mul_nonneg (hM.trans (le_max_left _ _)) (mul_nonneg hB hH),
    .of_forall fun s => ?_⟩
  let w := line u o s
  let ν := moved r j p z C f w
  let d := Run.move p w D
  have cc : ν.2.1.card ≤ C.card := Finset.card_image_le
  have cd : d.card ≤ D.card := Finset.card_image_le
  have ca : (ν.2.1 ∪ A).card ≤ N := (Finset.card_union_le _ _).trans (by unfold N; omega)
  have cy : (ν.2.1 ∪ d).card ≤ N := (Finset.card_union_le _ _).trans (by unfold N; omega)
  have gn : 0 ≤ r.gamma j p ν A := (gamma_range ..).1
  have decay : r.gamma j p ν A ≤ B*H*s^4 :=
    (gamma ν A ca).trans ((mul_le_mul_of_nonneg_left (cross s) hB).trans_eq (mul_assoc ..).symm)
  rw [mul_assoc (max M P)]
  constructor
  · have eq : g w = R ν A * r.gamma j p ν A := mul_right_comm _ _ _
    rw [eq,abs_of_nonneg (mul_nonneg (rn _ _) gn)]
    exact mul_le_mul ((refill ν A ca).trans (le_max_left _ _)) decay gn (hM.trans (le_max_left _ _))
  let T := -(t*(r.exitRate j p (ν.2.1 ∪ A) - r.exitRate j p (ν.2.1 ∪ d)))
  have ht' : Real.exp T ≤ E := CrossDecay.tilt v cold U j p ht _ _
  have on : 0 ≤ r.old j p ν A := old_nonneg a r.spacing j p ν A
  have old : r.old j p ν A ≤ L := CrossDecay.old_bound r.spacing ca
  have bound : a.κ*a.β*r.old j p ν A * R ν d * Real.exp T ≤ P :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left old kb.le) (refill ν d cy)
      (rn ν d) (mul_nonneg kb.le hL)) ht' (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg kb.le hL) hM)
  have eq : h w = a.κ*a.β*r.old j p ν A * R ν d * Real.exp T * r.gamma j p ν A := by
    change a.κ*a.β*r.old j p ν A * r.refill j p ν d * r.gamma j p ν A *
      Real.exp (r.localH j p ν d + T) = _
    rw [Real.exp_add]
    unfold R
    ring
  have nn := mul_nonneg (mul_nonneg (mul_nonneg kb.le on) (rn ν d)) (Real.exp_pos T).le
  rw [eq,abs_of_nonneg (mul_nonneg nn gn)]
  exact mul_le_mul (bound.trans (le_max_right _ _)) decay gn (hM.trans (le_max_left _ _))

end Orient.Swap.Jet
