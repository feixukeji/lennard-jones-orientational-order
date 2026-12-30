import Order.IdealBits
import Order.IdealGradient
import Order.WallColumns
import Order.SeamPositions
import Order.MiddleIndex

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Swap.Str
open Concrete

def idealCloud (a : Params) (j : ℕ) (l : ℝ) (p q : Period) (ν : Channel) (Y : Patch) :=
  (Concrete.square (a.M j)).image fun v => (q.wrap (physical a j l p ν Y v),(∅:Bits))

private lemma ideal_positions {r : Run} {j : ℕ} {p q : Period} {ν : Channel}
    (hb : 0 < r.a.β) (ang : q.angle = angle (r.a.R j) p ν)
    {Y : Patch} {u : Field (r.a.M j)} (period : Run.periodField (r.a.M j) Y = u) :
    ∃ x : Plane, idealCloud r.a j (r.spacing j) p q ν Y =
      Evo.physical q (Evo.Low.placeField r j q u x) := by
  let b : Lattice := ((r.a.M j/2:ℕ),(r.a.M j/2:ℕ))
  let x := √r.a.β • ((rotP q.angle).symm (centre (r.a.R j) p ν) - triPoint (r.spacing j) b)
  have same (i : Evo.Index r j) :
      physical r.a j (r.spacing j) p ν Y (siteLabel i) = Evo.Low.placeField r j q u x i := by
    have field : Y (siteLabel i) = u i := congrFun period i
    rw [physical,motion,← ang,field,show siteLabel i = Evo.Low.repIdx i-b from rfl,
      ← triPoint_sub,Evo.Low.placeField,Evo.positions,Evo.nominal]
    simp only [x,Evo.Low.repIdx,map_add,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply,
      smul_add,inv_smul_smul₀ (Real.sqrt_pos.mpr hb).ne']
    abel
  refine ⟨x,?_⟩
  rw [idealCloud,← labels_square,Finset.image_image,Evo.physical]
  exact Finset.image_congr fun i _ => Prod.ext (congrArg q.wrap (same i)) rfl

private lemma ideal_edge {M : ℕ} [NeZero M] {u : Field M} {B : ℝ}
    (hm : 0 < M) (edge : Evo.Low.Edges u B) (hb : 0 ≤ B) {v w b : Lattice}
    (step : hex (w-v+M • b) = 1) : ‖fullRead hm u v-fullRead hm u w‖ ≤ 2*B := by
  let x := Evo.Low.repIdx (rootSite hm)
  let d := w-v+M • b
  have read (y : Lattice) : fullRead hm u y = u (Evo.Low.red M (x+y)) := by
    rw [fullRead,Evo.Low.periodic_eq,Evo.Low.red_add]
    unfold x
    rw [Evo.Low.red_rep]
  have size : |(d.1:ℝ)|+|(d.2:ℝ)| ≤ 2 := by
    obtain ⟨i,eq⟩ := Rigid.hex_one.mp (show hex d = 1 from step)
    refine (Evo.Low.coords d).trans ?_
    rw [eq,show ‖triPoint 1 (eu i)‖ = 1 from Rigid.unit_norm i,mul_one]
  have delta := edge.delta (x+v) d
  rw [show x+v+d = x+w+M • b by unfold d; abel,Evo.Low.red_add (x+w),
    Evo.Low.red_mul,add_zero] at delta
  rw [read,read,norm_sub_rev]
  exact delta.trans (mul_le_mul_of_nonneg_right size hb)

theorem ideal_sewing {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (n : Numeric a) (v : a.Valid) (c : a.Cold) (sm : Evo.Low.Small a) (fine : Evo.Low.Fine a)
    (sp : (run a U).Spaced j) (ref : (run a U).reference j q)
    (ang : q.angle = (run a U).fitAngle j p ν) (hm : 0 < a.M j) (u : Field (a.M j))
    (fin : (run a U).complete j ((run a U).spacing j) (a.M j) u ≠ ⊤)
    (pos : ∀ w ∈ Concrete.square (a.M j), ‖fullRead hm u w‖ ≤ displacement (a.R j)) :
    let r := run a U
    let y := cut (Concrete.square (a.M j)) (fullRead hm u)
    let X := idealCloud a j (r.spacing j) p q ν y
    let e : Seam := ⟨false,true,∅,X,y,(a.M j)^2⟩
    e ∈ r.seams j p ν ∧ Run.periodField (a.M j) y = u := by
  intro r y X e
  let inst : NeZero (r.a.M j) := ⟨hm.ne'⟩
  let _ : NeZero (a.M j) := inst
  have period : Run.periodField (a.M j) y = u := by
    funext i
    have mem : siteLabel i ∈ Concrete.square (a.M j) := by
      rw [← labels_square]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    change y (siteLabel i) = u i
    rw [show y (siteLabel i) = fullRead hm u (siteLabel i) from ite_eq_left mem]
    exact congrFun (read_period hm u) i
  have cv : convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.M j) u ≠ ⊤ := fin
  have hb : 0 < a.b := v.2.2.2.2.2.2.2.1
  have edge := Evo.Low.edges hb c.1 cv
  have count : X.card = (a.M j)^2 := by
    obtain ⟨x,eq⟩ := ideal_positions (r := r) (j := j) (p := p) (ν := ν) (q := q) c.1 ang period
    change X = _ at eq
    rw [eq]
    exact (Evo.Low.seam_support (r := r) v c sm sp ref edge x).2.2
  have cap : 1620*a.b ≤ min (a.η/4) (r.spacing j*a.τ/1000) := by
    have ht := v.2.2.2.2.2.2.1
    have low : 16*a.η ≤ r.spacing j := sm.2.2 _ (sp.1 _ le_rfl).1
    exact le_min (by linarith only [sm.2.1,hb])
      (by linarith only [fine.2.2,hb,mul_le_mul_of_nonneg_right low ht.le])
  have tor : torus a j (r.spacing j) p ν = q :=
    torus_eq (r := r) (p := p) (ν := ν) ref ang
  have labels : supplied (a.R j) false true = Concrete.square (a.M j) := by
    simp [supplied,Params.M]
  have card : (supplied (a.R j) false true).card = (a.M j)^2 := complete_count _
  refine ⟨⟨?_,card.symm,?_⟩,period⟩
  · change sewing a j (r.spacing j) p ν false true X y ∅
    simp only [sewing,↓reduceIte,tor,labels,Finset.image_empty,Finset.union_empty,
      Finset.card_empty,add_zero]
    refine ⟨fun _ m => ite_eq_right m,by simp,by simp,rfl,by rw [← labels,card]; exact count,?_,?_⟩
    · intro w hw
      rw [show y w = fullRead hm u w from ite_eq_left hw]
      have one : 1 ≤ a.C*√a.β := one_le_mul_of_one_le_of_one_le n.big (by linarith only [sm.1])
      exact (pos w hw).trans (le_mul_of_one_le_left (by unfold displacement; positivity) one)
    intro v hv w hw b step
    rw [show y v = fullRead hm u v from ite_eq_left hv,
      show y w = fullRead hm u w from ite_eq_left hw]
    refine (ideal_edge hm edge (by positivity) (b := b) step).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left cap (Real.sqrt_nonneg _))
  change r.complete j (r.spacing j) (a.M j) (Run.periodField (a.M j) y) ≠ ⊤
  rw [period]
  exact fin

end Orient.Swap.Str
