import Order.InteriorJets
import Orient.Evo.Changes
import Order.StableCompletion
import Order.BitLocal

/-! Compare two exterior clouds in the same period. Integration clouds may
have arbitrary colours, so their geometric hypotheses omit the colour bound. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

def nearRadius (a : Params) (j : ℕ) := 100 * K₀ a * a.R j

namespace FlowLocal
open Swap

structure Data (a : Params) (U : Correction) (j : ℕ) (p : Period) : Prop where
  num : Numeric a
  valid : a.Valid
  cold : a.Cold
  scale : LocalScale a
  spaced : (run a U).Spaced j
  size : FillSize a j ((run a U).spacing j)
  small : a.τ ≤ 1/1000
  long : 1000*K₀ a*a.R j ≤ p.L

structure CloudOK (a : Params) (p : Period) (X : Cloud) : Prop where
  sep : separated p a.η X
  dom : ∀ x ∈ X, x.1 ∈ p.domain

structure Pair (a : Params) (j : ℕ) (p : Period) (z : Plane) (C E : Cloud) : Prop where
  left : CloudOK a p C
  right : CloudOK a p E
  agree : Swap.Agree p z (nearRadius a j) C E

def Near (a : Params) (j : ℕ) (p : Period) (z : Plane) (A : Cloud) :=
  ∀ x ∈ A, Close p z (2*K₀ a*a.R j) x.1

def Collar (a : Params) (j : ℕ) (p : Period) (z : Plane) (f : Patch) :=
  ∀ i ∈ band a j, ‖liftAt p z (f i)-z‖ ≤ 2*K₀ a*a.R j

variable {a : Params} {U : Correction} {j i : ℕ} {p : Period} {z x y : Plane}
  {C E A : Cloud} {d : ℝ} {f : Patch}

lemma scales (w : Window) : ∀ᶠ a in table w, a.τ ≤ 1/1000 ∧ 1000*K₀ a ≤ a.Lstar := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 7 < 26) 1000,
    knobs_large (by decide : 11 < 26) (1000*(30*(1+Gen.spacing w.m w.n)))] with h t k
  refine .of_forall fun _ _ _ => ⟨show (h 7)⁻¹ ≤ 1/1000 from ?_,k.le⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) t.le

lemma Data.one (q : Data a U j p) (i : ℕ) : 1 ≤ (a.R i:ℝ) :=
  q.scale.1.trans (radius_ge q.num i)

lemma Data.pos (q : Data a U j p) : 0 < a.R j :=
  Nat.cast_pos.mp (zero_lt_one.trans_le (q.one j))

lemma Data.reach_le (q : Data a U j p) (ij : i ≤ j) : reach a i ≤ 32*K₀ a*a.R j := by
  have b : 0 < a.B := by have := q.num.base; omega
  have k := zero_lt_one.trans_le (K_large a)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right b ij))) (by positivity)

lemma close_dist (h : Close p z d x) : sepDist p x z ≤ d := by
  obtain ⟨v,hv⟩ := h
  rw [add_sub_right_comm] at hv
  exact (Swap.sep_le p x z v).trans hv

lemma within (h : Close p z (2*K₀ a*a.R j) x) : Close p z (nearRadius a j) x := by
  have k := zero_lt_one.trans_le (K_large a)
  exact h.mono (by unfold nearRadius; gcongr; norm_num)

lemma distant (q : Data a U j p) (hx : Close p z (2*K₀ a*a.R j) x)
    (hy : ¬ Close p z (nearRadius a j) y) : 2*a.η ≤ sepDist p x y := by
  by_contra! bad
  obtain ⟨v,hv⟩ := p.sep_approx bad
  have close : Close p y (2*a.η) x := ⟨v,by rw [add_sub_right_comm]; exact hv.le⟩
  have k := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (a.R j)) (K_large a)
  apply hy
  exact (close_triangle hx (close_symm close)).mono (by
    unfold nearRadius
    linarith only [q.scale.2.1,q.one j,k])

lemma Pair.symm (h : Pair a j p z C E) : Pair a j p z E C :=
  ⟨h.right,h.left,h.agree.symm⟩

lemma Pair.union_agree (h : Pair a j p z C E) (A : Cloud) :
    Swap.Agree p z (nearRadius a j) (C ∪ A) (E ∪ A) :=
  fun x hx => by simp only [Finset.mem_union,h.agree x hx]

lemma Pair.restrict (h : Pair a j p z C E) : Swap.Agree p z (reach a j) C E := by
  have k := zero_lt_one.trans_le (K_large a)
  exact fun x hx => h.agree x (hx.mono (by unfold reach nearRadius; gcongr; norm_num))

lemma Pair.labels (h : Pair a j p z C E) (b : Collar a j p z f) (lab : f ∈ labels a j C) :
    f ∈ labels a j E := by
  refine ⟨lab.1,fun v hv => ?_,lab.2.2⟩
  obtain ⟨x,hx,e⟩ := lab.2.1 v hv
  exact ⟨x,(h.agree x (within (close_lift (by rw [← e]; exact b v hv)))).mp hx,e⟩

lemma Pair.disjoint (h : Pair a j p z C E) (na : Near a j p z A) (dis : Disjoint C A) :
    Disjoint E A :=
  Finset.disjoint_left.mpr fun x hx ha =>
    Finset.disjoint_left.mp dis ((h.agree x (within (na x ha))).mpr hx) ha

lemma Pair.add (h : Pair a j p z C E) (q : Data a U j p) (na : Near a j p z A)
    (ok : CloudOK a p (C ∪ A)) : Pair a j p z (C ∪ A) (E ∪ A) := by
  have cross (x) (hx : x ∈ A) (y) (hy : y ∈ E) (ne : x ≠ y) : a.η < sepDist p x.1 y.1 := by
    by_cases near : Close p z (nearRadius a j) y.1
    · exact ok.sep x (Finset.mem_union_right _ hx) y
        (Finset.mem_union_left _ ((h.agree y near).mpr hy)) ne
    exact (show a.η < 2*a.η by linarith only [q.valid.2.2.1]).trans_le (distant q (na x hx) near)
  refine ⟨ok,⟨?_,?_⟩,h.union_agree A⟩
  · intro x hx y hy ne
    rcases Finset.mem_union.mp hx with cx|ax <;> rcases Finset.mem_union.mp hy with cy|ay
    · exact h.right.sep x cx y cy ne
    · rw [p.sep_symm]; exact cross y ay x cx ne.symm
    · exact cross x ax y cy ne
    exact ok.sep _ (Finset.mem_union_right _ ax) _ (Finset.mem_union_right _ ay) ne
  intro x hx
  exact (Finset.mem_union.mp hx).elim (h.right.dom x)
    (fun m => ok.dom x (Finset.mem_union_right _ m))

end FlowLocal
end Orient.Evo
