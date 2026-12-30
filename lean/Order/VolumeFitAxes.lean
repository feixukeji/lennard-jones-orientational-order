import Order.VolumeFitDefs
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! Transport of the averaging blocks and of the two triangular basis
directions. A change of handedness is paired with the exchange of axes. -/
noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Evo.Volume.Fit
open Concrete

variable {a : Params} {j : ℕ} {p q : Period} {ν μ : Channel}
  {e : Plane ≃ᵢ Plane} {b : Bool}

lemma twice (b : Bool) (v : Lattice) : axis b (axis b v) = v := by cases b <;> rfl

lemma injective (b : Bool) : Function.Injective (axis b) :=
  (show Function.Involutive (axis b) from twice b).injective

lemma plus (b : Bool) (v w : Lattice) : axis b (v+w) = axis b v + axis b w := by cases b <;> rfl

lemma radius (b : Bool) (v : Lattice) : rad (axis b v) = rad v := by
  cases b
  · rfl
  exact max_comm _ _

lemma diff (e : Plane ≃ᵢ Plane) (u v : Plane) :
    e.toRealLinearIsometryEquiv (u-v) = e u - e v := by
  rw [map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_sub_sub_cancel_right]

lemma affine (e : Plane ≃ᵢ Plane) (u : Plane) :
    e u = e.toRealLinearIsometryEquiv u + e 0 := by
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_add_cancel]

lemma box_axis (b : Bool) (n : ℕ) (v : Lattice) :
    axis b v ∈ Concrete.box n ↔ v ∈ Concrete.box n := by
  cases b
  · rfl
  simp only [axis,↓reduceIte,Concrete.box,Finset.mem_product,Prod.fst_swap,Prod.snd_swap,and_comm]

lemma sum_axis (b : Bool) (n : ℕ) (X : Patch) :
    ∑ u ∈ Concrete.box n, X u = ∑ v ∈ Concrete.box n, X (axis b v) := by
  have eq : (Concrete.box n).image (axis b) = Concrete.box n := by
    ext v
    rw [Finset.mem_image]
    exact ⟨fun ⟨u,h,e⟩ => e ▸ (box_axis b n u).mpr h,fun h =>
      ⟨axis b v,(box_axis b n v).mpr h,twice b v⟩⟩
  have h := Finset.sum_image (f := X) (s := Concrete.box n) (injective b).injOn
  rwa [eq] at h

lemma block_eq (hr : 1000 ≤ a.R j) (m : fitMatch a j p q ν μ e b)
    (v : Lattice) (hv : v ∈ Rec.fitDirs) :
    Concrete.block (a.R j) q μ (axis b v) = e (Concrete.block (a.R j) p ν v) := by
  let B := Concrete.box (a.R j/16)
  let s := (21*a.R j/4 : ℕ)
  let X := fun u => liftAt p ν.1 (ν.2.2 (u+s • v))
  let Y := fun u => liftAt q μ.1 (μ.2.2 (u+s • axis b v))
  have match' (u) (hu : u ∈ B) : Y (axis b u) = e.toRealLinearIsometryEquiv (X u) + e 0 := by
    have in' : u+s • v ∈ band a j :=
      Rec.fit_inside (by omega) hv (Finset.mem_image_of_mem _ hu)
    have sm : axis b (s • v) = s • axis b v := by cases b <;> rfl
    unfold X Y
    rw [← sm,← plus,m.2 _ in',← affine]
  have nz : (B.card:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,by simp [B,Concrete.box]; omega⟩)).ne'
  change mean B Y = e (mean B X)
  rw [affine,mean,mean,sum_axis b _ Y,Finset.sum_congr rfl match',Finset.sum_add_distrib,
    Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_add,inv_smul_smul₀ nz,map_smul,map_sum]

lemma centre_eq (hr : 1000 ≤ a.R j) (m : fitMatch a j p q ν μ e b) :
    centre (a.R j) q μ = e (centre (a.R j) p ν) := by
  have h₁ := block_eq hr m (1,0) (by decide)
  have h₂ := block_eq hr m (-1,0) (by decide)
  have h₃ := block_eq hr m (0,1) (by decide)
  have h₄ := block_eq hr m (0,-1) (by decide)
  rw [affine]
  cases b <;> simp only [axis,↓reduceIte,Bool.false_eq_true,Prod.swap_prod_mk] at h₁ h₂ h₃ h₄ <;>
    simp only [centre,h₁,h₂,h₃,h₄,map_smul,map_add,
      IsometryEquiv.toRealLinearIsometryEquiv_apply] <;> module

lemma inverse_handed (h : handed e b) : handed e.symm b := by
  intro x y z
  have t := h (e.symm x) (e.symm y) (e.symm z)
  simp only [IsometryEquiv.apply_symm_apply] at t
  rw [t]
  cases b <;> simp

lemma inverse_match (m : fitMatch a j p q ν μ e b) : fitMatch a j q p μ ν e.symm b := by
  refine ⟨by rw [m.1,e.symm_apply_apply],fun i hi => ?_⟩
  have ha : axis b i ∈ band a j := by simpa only [band,mem_ofPred_eq,radius] using hi
  apply e.injective
  rw [← m.2 _ ha,twice b,e.apply_symm_apply]

-- Compare the two coordinates in an oriented orthonormal frame.
private def base (b : Bool) := triPoint 1 (axis b (1,0))

private lemma base_norm (b : Bool) : ‖base b‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  cases b <;> norm_num [norm_sq_coord,base,triPoint,axis,div_pow,Real.sq_sqrt]

private lemma base_inner (b : Bool) (l : ℝ) (i : Lattice) :
    inner ℝ (base b) (triPoint l i) = triPoint l (axis b i) 0 := by
  cases b <;> simp [inner_coord,base,axis,triPoint]
  linear_combination l * (i.2:ℝ) / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private lemma base_cross (b : Bool) (l : ℝ) (i : Lattice) :
    (if b then -Local.cross (base b) (triPoint l i) else Local.cross (base b) (triPoint l i)) =
      triPoint l (axis b i) 1 := by
  cases b <;> simp [Local.cross,base,axis,triPoint]
  ring

lemma rotation (h : handed e b) (θ : ℝ) :
    ∃ φ, ∀ (l : ℝ) (v : Lattice), rotP φ (triPoint l (axis b v)) =
      e.toRealLinearIsometryEquiv (rotP θ (triPoint l v)) := by
  let Q := e.toRealLinearIsometryEquiv
  obtain ⟨φ,eq⟩ := Rigid.turn (Q (rotP θ (base b)))
  rw [Q.norm_map,(rotP θ).norm_map,base_norm,one_smul] at eq
  refine ⟨φ,fun l v => ?_⟩
  let w := triPoint l v
  let y := (rotP φ).symm (Q (rotP θ w))
  have back : rotP φ y = Q (rotP θ w) := (rotP φ).apply_symm_apply _
  have hx : inner ℝ Rigid.E y = triPoint l (axis b v) 0 := by
    rw [← (rotP φ).inner_map_map,eq,back,Q.inner_map_map,(rotP θ).inner_map_map]
    exact base_inner b l v
  have hy : Local.cross Rigid.E y = triPoint l (axis b v) 1 := by
    rw [← Rigid.rot_cross φ,eq,back]
    have handed' := h 0 (rotP θ (base b)) (rotP θ w)
    simp only [sub_zero,← IsometryEquiv.toRealLinearIsometryEquiv_apply,Rigid.rot_cross] at handed'
    exact handed'.trans (base_cross b l v)
  have out : y = triPoint l (axis b v) := by
    apply plane_ext
    · simpa [inner_coord,Rigid.E] using hx
    simpa [Local.cross,Rigid.E] using hy
  exact (congrArg (rotP φ) out.symm).trans back

end Orient.Evo.Volume.Fit
