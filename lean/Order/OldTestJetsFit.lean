import Order.OldTestJetsScale
import Order.OldTestJetsArg
import Order.LocalHJetsMotion
import Order.FittingSites

noncomputable section
open LJ LJ.Local Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

def shiftedPatch (p : Period) (M : Cloud) (I : Finset Lattice) (F : Patch) (u : Map) : Patch :=
  fun i => if i ∈ I then shiftSite p M u (F i) else 0

namespace OldTest

structure Data (a : Params) (j : ℕ) (l : ℝ) (p : Period) (z : Plane) (Y C M : Cloud)
    (f F : Patch) : Prop extends Scale a j l where
  hp : a.radius j ≤ p.L
  sep : separated p a.η Y
  dom : ∀ y ∈ Y, y.1 ∈ p.domain
  cy : C ⊆ Y
  cm : C ⊆ M
  lab : f ∈ labels a j C
  near : ∀ i ∈ extend (patch (a.R j) true), F i ∈ support p Y ∧ ‖F i-z‖ ≤ 40*K₀ a*a.R j
  fixed : ∀ i ∈ band a j, F i = liftAt p z (f i)

variable {a : Params} {j : ℕ} {l : ℝ} {p : Period} {z : Plane}
  {Y C M : Cloud} {f F : Patch} {X : Cloud}

def channel (a : Params) (j : ℕ) (p : Period) (z : Plane) (C : Cloud) (f : Patch)
    (u : Map) : Channel :=
  (z,Run.move p u C,fun i => if i ∈ band a j then p.wrap (u (f i)) else 0)

def relativeField (a : Params) (j : ℕ) (p : Period) (M : Cloud) (z : Plane) (F : Patch)
    (u : Map) : Patch := fun i =>
  if i ∈ extend (patch (a.R j) true) then shiftSite p M u (F i) - z else 0

variable (h : Data a j l p z Y C M f F)
include h

lemma field_coord (X : Cloud) (i : Lattice) :
    V X (a.R j) 2 (fun u => relativeField a j p M z F u i) := by
  by_cases hi : i ∈ extend (patch (a.R j) true)
  · simp only [relativeField,ite_eq_left hi]
    exact shiftSite_coord p M X h.one ((h.near i hi).2.trans
      ((mul_le_mul_of_nonneg_right h.ksmall (Nat.cast_nonneg _)).trans_eq (pow_two _).symm))
  simp only [relativeField,ite_eq_right hi]
  exact V.const _ (by rw [norm_zero]; positivity)

private lemma block_coord (X : Cloud) {v : Lattice} (hv : v ∈ Rec.fitDirs) :
    V X (a.R j) 2 (fun u => Concrete.block (a.R j) p (channel a j p z C f u) v-z) := by
  let B := Concrete.box (a.R j/16)
  let idx := fun w => w+Rec.fitSite (a.R j) v
  let P := fun u w => liftAt p z ((channel a j p z C f u).2.2 (idx w))
  have pos : (B.card:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,by simp [B,Concrete.box]; omega⟩)).ne'
  have eq (u) : Concrete.block (a.R j) p (channel a j p z C f u) v - z =
      mean B (fun w => P u w-z) := by
    change mean B (P u) - z = _
    rw [mean,mean,Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub,inv_smul_smul₀ pos]
  simp_rw [eq]
  refine V.mean (F := fun u w => P u w-z) h.one fun w hw => ?_
  have m : idx w ∈ band a j :=
    Rec.fit_inside (by have := h.big; omega) hv (Finset.mem_image_of_mem _ hw)
  obtain ⟨x,hx,e⟩ := h.lab.2.1 _ m
  have dom : f (idx w) ∈ p.domain := e.symm ▸ h.dom x (h.cy hx)
  have mob : f (idx w) ∈ M.image Prod.fst := Finset.mem_image.mpr ⟨x,h.cm hx,e.symm⟩
  have inc : idx w ∈ extend (patch (a.R j) true) := by
    have ⟨_,_⟩ := m
    exact in_extended (in_patch (by omega) (by omega))
  have b := (h.near _ inc).2
  have close : ‖liftAt p z (f (idx w))-z‖ ≤ 2*(20*K₀ a*a.R j) := by
    rw [← h.fixed _ m]; exact b.trans_eq (by ring)
  refine (field_coord h X (idx w)).congr ?_
  filter_upwards [LocalBound.near_lift (by linarith only [h.room h.hp]) dom close] with u hu
  simp only [relativeField,ite_eq_left inc,h.fixed _ m,shiftSite,liftMotion,wrap_liftAt z dom,
    mobile,ite_eq_left mob,P,channel,ite_eq_left m,hu]

lemma centre_coord (X : Cloud) :
    V X (a.R j) 5 (fun u => centre (a.R j) p (channel a j p z C f u)-z) := by
  have r : (2:ℝ) ≤ a.R j := by linarith only [h.hr]
  have b := (((block_coord h X (v := (1,0)) (by decide)).add
    (block_coord h X (v := (-1,0)) (by decide)) r).add
    ((block_coord h X (v := (0,1)) (by decide)).raise h.one (by decide : 2 ≤ 3)) r).add
    ((block_coord h X (v := (0,-1)) (by decide)).raise h.one (by decide : 2 ≤ 4)) r
  refine (b.smul (by norm_num : |(4:ℝ)⁻¹| ≤ 1)).congr (.of_forall fun u => ?_)
  dsimp only [centre]
  module

lemma matrix_coord (X : Cloud) :
    let B := fun u => matrix (a.R j) p (channel a j p z C f u)
    V X (a.R j) 5 (fun u => (B u).1) ∧ V X (a.R j) 5 (fun u => (B u).2) := by
  intro B
  have r : (2:ℝ) ≤ a.R j := by linarith only [h.hr]
  let q := (2*((21*a.R j/4:ℕ):ℝ))⁻¹
  have qp : |q| ≤ 1 := by
    have ht : 1 ≤ ((21*a.R j/4:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ 21*a.R j/4 by have := h.big; omega)
    rw [abs_of_nonneg (by unfold q; positivity : 0 ≤ q)]
    exact inv_le_one_of_one_le₀ (by linarith)
  let U := fun u => Concrete.block (a.R j) p (channel a j p z C f u)
  have pair (v w) (hv : v ∈ Rec.fitDirs) (hw : w ∈ Rec.fitDirs) :
      V X (a.R j) 3 (fun u => U u v - U u w) := by
    simpa only [sub_sub_sub_cancel_right,U] using
      (block_coord h X hv).sub (block_coord h X hw) r
  have b := pair (1,0) (-1,0) (by decide) (by decide)
  have c := pair (0,1) (0,-1) (by decide) (by decide)
  refine ⟨(b.smul qp).raise h.one (by decide),?_⟩
  have dbl := c.add c r
  simp only [← two_smul ℝ] at dbl
  have inv : |(√3)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (√3)⁻¹)]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by norm_num))
  exact ((dbl.sub (b.raise h.one (by decide : 3 ≤ 4)) r).smul inv).smul qp

end OldTest
end Orient.Swap.Jet
