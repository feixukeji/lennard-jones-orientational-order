import Orient.Swap.Loc.Full
import Orient.Swap.Loc.Insert

/-! Feasibility on the three physical seams follows by recovering the
zero-bit factor for each middle root. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j k : ℕ} {p q : Period} {ν : Channel}
  {e : Seam} {v : Lattice} {X : Cloud}

lemma strict_bit {r : Run} {x : Plane}
    (on : r.gate p X x k = 1) (pos : r.bit p X (x,∅) k ≠ 0) :
    ∀ z ∈ r.args p X x k, z < 1 := by
  intro z hz
  by_contra! bad
  apply pos
  rw [surely on (by simp : k ∉ (∅:Bits)),Run.survival]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨z,hz,?_⟩)
  rw [wallWeight,ite_eq_left (by rw [wall,ite_eq_right (by linarith),ite_eq_right (by linarith)])]

def seamPeriod (p q : Period) (e : Seam) := if e.periodic then q else p
def seamCloud (ν : Channel) (e : Seam) :=
  if e.periodic then e.physical else ν.2.1 ∪ e.physical

def seamField (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  physical r.a j (r.spacing j) p ν e.field

def centredField (p : Period) (Y : Patch) (v : Lattice) :=
  fun u => Y (v+u) + (p.wrap (Y v) - Y v)

def PhysicalCharts (r : Run) (j : ℕ) (p q : Period) (ν : Channel) :=
  ∀ e ∈ r.seams j p ν, (e.periodic = false ∨ e.oldCore = true) →
    let b := seamPeriod p q e
    let Y := seamField r j p ν e
    ∀ v, midRoot (r.a.R j) v → ∀ k ≤ r.a.topBit j,
      FullPatch r.a (r.spacing (birth r.a k)) (2^k) (support b (seamCloud ν e))
        (b.wrap (Y v)) (centredField b Y v)

lemma supplied_mid (m : midRoot (a.R j) v) :
    v ∈ supplied (a.R j) e.oldCore e.periodic := by
  obtain ⟨lo,hi⟩ := m
  have h := Finset.mem_filter.mp ((annulus_mem (v := v) (R := a.R j)).mpr ⟨by omega,by omega⟩)
  exact Finset.mem_filter.mpr ⟨h.1,.inr (by omega),.inr (by omega)⟩

lemma seam_bit (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) (kind : e.periodic = false ∨ e.oldCore = true)
    (m : midRoot (a.R j) v) (hk : k ≤ a.topBit j) :
    let r := run a U
    let b := seamPeriod p q e
    let Y := seamField r j p ν e
    let X := seamCloud ν e
    separated b a.η X ∧ r.bit b X (b.wrap (Y v),∅) k ≠ 0 := by
  intro r b Y X
  have g := he.1.2.2.2.1
  have ht : torus a j (r.spacing j) p ν = q := torus_eq (r := r) (p := p) (ν := ν) ref ha
  have mem : (b.wrap (Y v),∅) ∈ e.physical := by
    rw [g]
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,supplied_mid m,?_⟩)
    change ((if e.periodic then torus a j (r.spacing j) p ν else p).wrap (Y v),∅) = _
    rw [ht]
    rfl
  have useBits {Z : Cloud} (h : r.bits j b X Z ≠ 0) (w : (b.wrap (Y v),∅) ∈ Z) :=
    Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h _ w) k
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have supp := he.2.2
  cases h : e.periodic with
  | true =>
    have old : e.oldCore = true := kind.resolve_left (by simp [h])
    simp only [h,old,↓reduceIte] at supp
    have per : b = torus a j (r.spacing j) p ν := by simp [b,seamPeriod,h,ht]
    have whole : X = e.physical := by simp [X,seamCloud,h]
    have hx : r.sectorOK j b X ∧ 0 < r.W j b X := by
      rw [per,whole]
      exact ⟨supp.1,supp.2.2⟩
    exact ⟨hx.1.1,useBits (right_ne_zero_of_mul hx.2.ne') (whole.symm ▸ mem)⟩
  | false =>
    simp only [h,Bool.false_eq_true,↓reduceIte] at supp
    have pe : b = p := by simp [b,seamPeriod,h]
    have whole : X = ν.2.1 ∪ e.physical := by simp [X,seamCloud,h]
    have pos : 0 < r.gamma j b ν e.physical := pe.symm ▸ supp.1
    rw [Run.gamma] at pos
    split at pos
    next hd =>
      have bit : r.bits j b X (e.physical ∪ r.retained j b ν) ≠ 0 := by
        rw [whole]
        exact right_ne_zero_of_mul pos.ne'
      exact ⟨whole.symm ▸ hd.1,useBits bit (Finset.mem_union_left _ mem)⟩
    exact (lt_irrefl _ pos).elim

theorem mid_feasible (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (sc : SpokeScale (wider a)) (sp : (run a U).Spaced j)
    (hp : a.η ≤ p.L) (hq : a.η ≤ q.L) (ref : (run a U).reference j q)
    (ha : q.angle = (run a U).fitAngle j p ν)
    (charts : PhysicalCharts (run a U) j p q ν) (he : e ∈ (run a U).seams j p ν) :
    MidFeasible (run a U) j p ν e := by
  by_cases kind : e.periodic = false ∨ e.oldCore = true
  · let r := run a U
    let b := seamPeriod p q e
    let Y := seamField r j p ν e
    have hL : a.η ≤ b.L := by unfold b seamPeriod; split <;> assumption
    refine middle_of_roots rs n v fun w m k hk => ?_
    obtain ⟨sep,bit⟩ := seam_bit ref ha he kind m hk
    have u : birth a k ≤ j := by
      unfold birth
      split
      · exact Nat.find_min' _ hk
      exact Nat.zero_le _
    have hl := spacing_range v sp u
    have full := charts e he kind w m k hk
    have on : r.gate b (seamCloud ν e) (b.wrap (Y w)) k = 1 :=
      full_gate sc v.2.2.2.2.2.2.1 hl sep hL full
    rw [scaled_physical (j := j) (r.spacing j) p ν]
    intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    have mem : d ∈ lengths (centredField b Y w) 0 k := by
      refine aligned_lengths (v := 0) (i := 0) (b := -(b.wrap (Y w)-Y w))
        (G := fun u => Y (w+u)) ?_ _ ?_
      · intro u _
        simp [aligned,centredField,turn_id]
        abel
      simp only [lengths,zero_add]
      exact hd
    exact strict_bit on bit _ (List.mem_map.mpr ⟨d,chart_covers sc v.2.2.2.2.2.2.1
      hl sep hL full d mem,rfl⟩)
  exact ideal_middle rs n v he (by cases h : e.periodic <;> simp_all)
    (by cases h : e.oldCore <;> simp_all)

end Orient.Swap
