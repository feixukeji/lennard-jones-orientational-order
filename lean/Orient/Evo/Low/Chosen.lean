import Orient.Evo.Low.Charts
import Orient.Evo.Low.Frames

noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {X Y : Patch} {l θ τ : ℝ} {s : ℕ}

lemma RegularNet.chosen (h : RegularNet X l θ τ) (u : Lattice)
    (gate : gateOn (range X) l τ (X u) s ≠ 0) :
    ∃ i, ∀ v, hex v ≤ 4*s+1 → chart (range X) l τ (X u) s v = X (u+spin i v) := by
  let m := placements (range X) (X u) s
  let f := factor (range X) l τ s
  have ex : ∃ Y ∈ m, 0 < f Y := by
    by_contra! bad
    have z : ∑' Y : m, f Y.val ≤ 0 := tsum_nonpos fun Y => bad _ Y.property
    have a := div_nonpos_of_nonpos_of_nonneg z (by norm_num : (0:ℝ) ≤ 6)
    exact gate (by unfold gateOn; rw [max_eq_left a,min_eq_right zero_le_one])
  let first := fun Y : Patch => toLex (Y (1,0) 0,Y (1,0) 1)
  let P := fun i : Fin 6 => X (u+eu i)
  let F := fun i : Fin 6 => toLex (P i 0,P i 1)
  let J := Finset.univ.filter fun i => ∃ Y ∈ m, 0 < f Y ∧ Y (1,0) = P i
  have e (Y : Patch) (a : Y ∈ m) (b : 0 < f Y) : ∃ i ∈ J, first Y = F i := by
    obtain ⟨i,d⟩ := h.develops a b
    have t : Y (1,0) = P i := by
      have q := d (eu 0) (by rw [hex_eu]; omega)
      rw [spin_eu,add_zero] at q
      exact q
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Y,a,b,t⟩,by simp only [first,F,t]⟩
  obtain ⟨A,d,v⟩ := ex
  obtain ⟨i,hi,_⟩ := e A d v
  obtain ⟨k,hk,le⟩ := J.exists_min_image F ⟨i,hi⟩
  obtain ⟨Y,a,b,w⟩ := (Finset.mem_filter.mp hk).2
  have choice : ∃ Z ∈ m, 0 < f Z ∧ ∀ W ∈ m, 0 < f W → first Z ≤ first W := by
    refine ⟨Y,a,b,fun W hW t => ?_⟩
    obtain ⟨j,hj,eq⟩ := e _ hW t
    rw [eq,show first Y = F k by simp only [first,F,w]]
    exact le _ hj
  have z : chart (range X) l τ (X u) s = choice.choose := by
    unfold chart
    dsimp only
    rw [dite_eq_left choice]
  rw [z]
  exact h.develops choice.choose_spec.1 choice.choose_spec.2.1

lemma hex_scale (n : ℤ) (i : Fin 6) : hex (n • eu i) ≤ n.natAbs := by
  fin_cases i <;> norm_num [hex,rad,eu]

lemma turn_small (i : Fin 6) (b : Bool) {v : Lattice} (h : Square s v) :
    hex (turn i b v) ≤ 4*s+1 := by
  refine (hex_add _ _).trans ((Nat.add_le_add (hex_scale _ _) (hex_scale _ _)).trans ?_)
  unfold Square at h
  omega

lemma point_zsmul (l : ℝ) (n : ℤ) (v : Lattice) :
    triPoint l (n • v) = n • triPoint l v := by
  ext k
  fin_cases k <;> simp [triPoint] <;> ring

def scaledRot (p : Period) (β : ℝ) : Map :=
  (Real.sqrt β)⁻¹ • (rotP p.angle).toLinearEquiv.toLinearMap

lemma scaledRot_norm (p : Period) (β : ℝ) (y : Plane) :
    ‖scaledRot p β y‖ = (Real.sqrt β)⁻¹ * ‖y‖ := by
  change ‖(Real.sqrt β)⁻¹ • rotP p.angle y‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by positivity),LinearIsometryEquiv.norm_map]

lemma framing {r : Run} {j : ℕ} [NeZero (r.a.M j)] {p : Period} {u : Field (r.a.M j)}
    {x : Plane} {z : Lattice} {i : Fin 6}
    (eq : ∀ v, hex v ≤ 4*s+1 → Y v = net r j p u x (z+spin i v))
    (k : Fin 6) (b : Bool) :
    ∃ a d : Plane, Framed s (scaledRot p r.a.β) a d (Y ∘ turn k b)
      (periodic u (red (r.a.M j) z) ∘ turn (i+k) b) := by
  let t := fun m => rotP p.angle (triPoint (r.spacing j) (eu m))
  let m := if b then i+k-1 else i+k+1
  refine ⟨t (i+k),t m,⟨?_⟩⟩
  intro v w hv hw
  have d (q : Lattice) (hq : Square s q) :
      (Y ∘ turn k b) q = rotP p.angle (triPoint (r.spacing j) z) +
        (q.1 • t (i+k) + q.2 • t m) +
        scaledRot p r.a.β ((periodic u (red (r.a.M j) z) ∘ turn (i+k) b) q + x) := by
    rw [Function.comp_apply,eq _ (turn_small _ _ hq),spin_turn,net,tri_add,red_add,
      Function.comp_apply,periodic_eq,map_add,map_add,map_smul]
    simp only [turn,tri_add,point_zsmul,map_add,map_zsmul,t,m,smul_add]
    rfl
  rw [d v hv,d w hw,add_sub_add_comm,add_sub_add_left_eq_sub,← map_sub,add_sub_add_right_eq_sub,
    add_sub_add_comm,sub_smul,sub_smul]

end Orient.Evo.Low
