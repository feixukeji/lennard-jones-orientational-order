import Order.WallFactors
import Order.BulkTransfer

/-! A change of first spoke permutes the whole family of wall
measurements, including along a line of perturbed arguments. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory Topology
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

lemma argument_norm (a : Params) {k : ℕ} (d : Mod.Test k) (X : Patch) :
    ‖wallArgument a d X‖ =
      ‖√((2:ℝ)^k)/(a.b*√a.β)‖*frob ((tests (2^k)).get d X) := by
  rw [wallArgument,norm_smul]
  exact congrArg (‖√((2:ℝ)^k)/(a.b*√a.β)‖*·) (fourCoords_norm _)

lemma aligned_wall {α : Type} (a : Params) (k : ℕ) (X Y : α → Patch) (h : Fin 6)
    (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (eq : ∀ x, ∀ v ∈ ball (4*2^k), Q (X x v) = Y x (turn h false v))
    (F : (α → ℝ) → ℝ) :
    (∑ d : Mod.Test k, F (fun x => ‖wallArgument a d (X x)‖)) =
      ∑ d : Mod.Test k, F (fun x => ‖wallArgument a d (Y x)‖) := by
  let c := ‖√((2:ℝ)^k)/(a.b*√a.β)‖
  let G := fun f : α → Plane × Plane => F (fun x => c*frob (f x))
  have same (f : Patch → Plane × Plane) (hf : f ∈ tests (2^k)) :
      G (fun x => f (X x)) = G (fun x => f (Y x ∘ turn h false)) := by
    refine congrArg F (funext fun x => ?_)
    have t := Rec.Fibre.test_shift (X := Q ∘ X x) (Y := Y x ∘ turn h false)
      (z := 0) (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (fun v hv => by
        simp only [Function.comp_apply,eq x v hv,add_zero]) hf
    dsimp only
    rw [← t,test_isometry Q _ hf]
    simp only [frob,Q.norm_map]
  have perm := ((family_rotation (2^k) h Y).map G).sum_eq
  simp only [List.map_map,Function.comp_def,Mod.list_index] at perm
  simp only [argument_norm]
  exact (sum_congr rfl fun d _ => same _ (List.get_mem _ d)).trans perm

lemma wall_shift_deriv {a : Params} (hb : 0 < a.b) (hβ : 0 < a.β) (n : ℕ) {k : ℕ}
    (d : Mod.Test k) (h q : Patch) :
    wallShift a n d h q =
      deriv (fun t : ℝ => Radial.cut (Radial.join n)
        ‖wallArgument a d (q + t • (√a.β • h))‖) 0 := by
  have eq (t : ℝ) : wallArgument a d (q + t • (√a.β • h)) =
      wallArgument a d q + t • ((√(2^k)/a.b) • testAt d h) := by
    simp only [wallArgument,map_add,map_smul,smul_add,smul_smul]
    have := sqrt_pos.mpr hβ
    congr 2
    field_simp
  simp_rw [eq]
  exact (Mod.Line.along ((Mod.penalty_smooth (Radial.join_mem n)).contDiffAt
    (x := wallArgument a d q)) ((√(2^k)/a.b) • testAt d h)).first.deriv.symm

lemma test_ideal {k : ℕ} (d : Mod.Test k) (x : ℝ) : testAt d (triPoint x) = 0 := by
  have affine : AffinePatch (triPoint x) := fun i j => by rw [triPoint_add,triPoint_zero,sub_zero]
  change fourCoords ((tests _).get d (triPoint x)) = _
  rw [affine.vanish (List.get_mem _ d),map_zero]

lemma wall_linear (a : Params) (n : ℕ) {k : ℕ} (d : Mod.Test k) (q : Patch) :
    ∃ f : Patch →ₗ[ℝ] ℝ, ∀ h : Patch, h 0 = 0 → wallShift a n d h q = f h :=
  ⟨(fderiv ℝ (Mod.penalty (Radial.join n)) (wallArgument a d q)).toLinearMap.comp
    ((√((2:ℝ)^k)/a.b) • testAt d), fun _ _ => rfl⟩

lemma wall_continuous (a : Params) (n : ℕ) {k : ℕ} (d : Mod.Test k)
    {m : ℕ} (Q : Vec m → Patch) (sm : ∀ u, ContDiff ℝ 6 (fun z => Q z u)) (h : Patch) :
    Continuous (fun z => wallShift a n d h (Q z)) := by
  let X : Vec m → Vec 4 := fun z => testAt d (Q z)
  have cont : Continuous X := by
    rw [Metric.continuous_iff]
    intro z ε he
    have small : ∀ᶠ u in 𝓝 z, ∀ v ∈ ball (4*2^k), ‖Q u v-Q z v‖ < ε/480 := by
      refine (eventually_all_finset _).mpr fun v _ => ?_
      exact ((sm v).continuous.continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by rw [sub_self,norm_zero]; positivity : ‖Q z v-Q z v‖ < ε/480))
    obtain ⟨δ,hd,near⟩ := Metric.eventually_nhds_iff.mp small
    refine ⟨δ,hd,fun u hu => ?_⟩
    rw [dist_eq_norm,show X u - X z = testAt d (Q u-Q z) from (map_sub ..).symm]
    exact (testAt_bound d _ (by positivity : 0 ≤ ε/480) fun v hv =>
      (near hu v (Rec.Fibre.in_ball.mpr hv)).le).trans_lt (by linarith only [he])
  have arg : Continuous (fun z => wallArgument a d (Q z)) :=
    (continuous_const (y := √((2:ℝ)^k)/(a.b*√a.β))).smul cont
  exact (((Mod.penalty_smooth (Radial.join_mem n)).continuous_fderiv
    (by norm_num)).comp arg).clm_apply continuous_const

end Orient.Vib.Pinned.Net
