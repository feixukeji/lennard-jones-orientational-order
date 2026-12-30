import Order.ExchangeMotionScale
import Order.SeamOutput

noncomputable section
open LJ LJ.Local Real
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Swap.Str.ExchangeMotion
open Concrete

variable {a : Params} {U : Correction} {j n : ℕ} {p : Period} {ν : Channel} {x y : Seam}

def tight (a : Params) (j k : ℕ) (l : ℝ) (X : Patch) :=
  ∀ v ∈ region (a.R j) k, ∀ i, v+eu i ∈ region (a.R j) k →
    ‖X v-X (v+eu i)‖ ≤ limit a l / 4

lemma input_fit (hx : x ∈ (run a U).seams j p ν) :
    fitField a j ((run a U).spacing j) x.oldCore x.periodic x.field :=
  ⟨hx.1.1,hx.1.2.2.2.2.2⟩

lemma old_tight (sc : Bounds a j (n+1) ((run a U).spacing j))
    (hx : oldStrip (run a U) j n p ν x) :
    tight a j (n+1) ((run a U).spacing j) x.field := by
  obtain ⟨_,F,reg,eq⟩ := hx
  rw [show (run a U).a = a from rfl] at reg eq
  intro v hv i hw
  have mv := (Finset.mem_filter.mp hv).1
  have mw := (Finset.mem_filter.mp hw).1
  obtain ⟨lo,hi⟩ := annulus_mem.mp mv
  simp only [regularity,ne_eq,mul_eq_zero,not_or] at reg
  have z := Finset.prod_ne_zero_iff.mp reg.1.1.2 (v,i) (full_faces sc.big lo hi.le i)
  rw [eq v hv,eq _ hw,field,field,ite_eq_left mv,ite_eq_left mw,← smul_sub,← map_sub,
    norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),LinearIsometryEquiv.norm_map]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)) sc.old
  dsimp only at z
  split at z
  · exact cap_support sc.cp z
  next h => exact (h ⟨v,by simp,by omega,by omega⟩).elim

-- The centred labels undo the translation by half the side of the square.
private lemma read_square {M : ℕ} [NeZero M] (Y : Patch) {v : Lattice}
    (hv : v ∈ Concrete.square M) :
    Y v = Run.periodField M Y (Evo.Low.red M ((((M/2:ℕ),(M/2:ℕ)) : Lattice) + v)) := by
  rw [← labels_square] at hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  let z : Lattice := ((M/2:ℕ),(M/2:ℕ))
  have eq : z + siteLabel i = Evo.Low.repIdx i :=
    add_sub_cancel z (Evo.Low.repIdx i)
  rw [eq,Evo.Low.red_rep]
  rfl

lemma ideal_tight (sc : Bounds a j (n+1) ((run a U).spacing j)) (valid : a.Valid)
    (cold : a.Cold) (hy : y ∈ (run a U).seams j p ν) (ho : y.oldCore = false)
    (ht : y.periodic = true) :
    tight a j (n+1) ((run a U).spacing j) y.field := by
  let r := run a U
  have hm : 0 < a.M j := by unfold Params.M; have := sc.big; omega
  let _ : NeZero (a.M j) := ⟨hm.ne'⟩
  have fin := hy.2.2
  simp only [ht,ho,Bool.false_eq_true,↓reduceIte] at fin
  have cv : convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.M j)
      (Run.periodField (a.M j) y.field) ≠ ⊤ := fin
  have hb : 0 < a.b := valid.2.2.2.2.2.2.2.1
  have edge := Evo.Low.edges hb cold.1 cv
  have mem {v} (hv : v ∈ region (a.R j) (n+1)) : v ∈ Concrete.square (a.M j) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  intro v hv i hw
  have step : |((eu i).1:ℝ)| + |((eu i).2:ℝ)| ≤ 2 := by
    refine (Evo.Low.coords (eu i)).trans ?_
    rw [show ‖triPoint 1 (eu i)‖ = 1 from Rigid.unit_norm i,mul_one]
  rw [read_square y.field (mem hv),read_square y.field (mem hw),← add_assoc,norm_sub_rev]
  exact (edge.delta _ (eu i)).trans ((mul_le_mul_of_nonneg_right step (by positivity)).trans
    sc.ideal)

end Orient.Swap.Str.ExchangeMotion
