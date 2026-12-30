import Orient.Swap.Loc.OldShell

/-! An unordered lifted disc, and the separation and support conclusions
needed for a completion. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

structure Interior (R : ℕ) (p : Period) (z : Plane) (Y : Patch) (A : Cloud) : Prop where
  all : ∀ x ∈ A, x.1 ∈ p.domain ∧ x.2 = ∅ ∧ ∃ v, rad v < 5*R ∧ Y v = liftAt p z x.1
  each : ∀ v, rad v < 5*R → ∃ x ∈ A, Y v = liftAt p z x.1

namespace Source
variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {A B : Cloud}
  {F Y : Patch} {v : Lattice} {x y : Plane × Bits}
  (h : Source a j l p ν B F)
  (pert : Perturbed a j l p ν F Y) (ins : Interior (a.R j) p ν.1 Y A)
include h pert ins

lemma interior_poly (hx : x ∈ A) : x.1 ∈ polygon a j p ν := by
  obtain ⟨dom,_,w,hw,e⟩ := ins.all x hx
  have r := h.rp
  refine ⟨dom,inside_congr (by omega) (fun _ g => h.fixed_boundary g) ?_⟩
  rw [← e]
  exact h.filled_inside pert hw

lemma disjoint : Disjoint ν.2.1 A :=
  Finset.disjoint_left.mpr fun _ hx hy => (h.good.2.2.2.2.1 _ hx).2 (h.interior_poly pert ins hy)

lemma lift_label (hv : v ∈ patch (a.R j) false) (hy : y ∈ ν.2.1 ∪ A) {d : Lattice}
    (near : ‖y.1+p.shift d-Y v‖ < 1.4*l j) :
    ∃ w, rad w ≤ 6*a.R j ∧ Y w = y.1+p.shift d ∧ (y ∈ A ↔ rad w < 5*a.R j) := by
  rcases Finset.mem_union.mp hy with outside|inside
  · obtain ⟨w,lo,hi,e⟩ := h.exterior_label pert hv outside near
    exact ⟨w,hi,e,iff_of_false (Finset.disjoint_left.mp (h.disjoint pert ins) outside) lo.not_gt⟩
  obtain ⟨_,_,w,hw,e⟩ := ins.all y inside
  have g := refill_patch.mp hv
  have b := h.long_center (by omega : rad v ≤ 6*a.R j) (h.filled_near pert (by omega))
  have lp := h.size.pos
  have t : liftAt p ν.1 y.1 = y.1+p.shift d := centered d (by
    linarith [norm_sub_le_norm_sub_add_norm_sub (y.1+p.shift d) (Y v) ν.1])
  exact ⟨w,by omega,e.trans t,iff_of_true inside hw⟩

lemma interior_sep (hx : x ∈ A) (hy : y ∈ ν.2.1 ∪ A) (ne : x ≠ y) :
    a.η < sepDist p x.1 y.1 := by
  obtain ⟨dom,off,v,hv,eq⟩ := ins.all x hx
  have g : v ∈ patch (a.R j) false := refill_patch.mpr (by omega)
  have lp := h.size.pos
  refine lt_of_lt_of_le (show a.η < 0.99*l j by linarith [h.size.gap]) (le_ciInf fun k => ?_)
  let d := -liftIndex p x.1 ν.1-k
  have e : ‖x.1-y.1+p.shift k‖ = ‖y.1+p.shift d-Y v‖ := by
    change Y v = x.1-p.shift (liftIndex p x.1 ν.1) at eq
    unfold d
    rw [eq,shift_sub,shift_neg,← norm_neg (x.1-y.1+p.shift k)]
    congr 1
    abel
  rw [e]
  by_contra! bad
  obtain ⟨w,hw,r,inside⟩ := h.lift_label pert ins g hy (d := d) (by linarith)
  have diff : w ≠ v := by
    rintro rfl
    obtain ⟨dy,oy,_⟩ := ins.all y (inside.mpr hv)
    apply ne
    have t : p.wrap (y.1+p.shift d) = y.1 := by
      simpa only [shift_neg,sub_neg_eq_add] using wrap_shift dy (-d)
    rw [← r,eq,wrap_liftAt _ dom] at t
    exact Prod.ext t (off.trans oy.symm)
  rw [← r] at bad
  exact bad.not_ge (h.field_sep pert (by omega) hw diff)

lemma sep_new : separated p a.η (ν.2.1 ∪ A) := by
  intro x hx y hy ne
  rcases Finset.mem_union.mp hx with outside|inside
  · rcases Finset.mem_union.mp hy with out|ins'
    · exact h.good.1 _ (Finset.mem_union_left _ outside) _ (Finset.mem_union_left _ out) ne
    have symm : sepDist p y.1 x.1 ≤ sepDist p x.1 y.1 := by
      refine le_ciInf fun k => (sep_le p y.1 x.1 (-k)).trans_eq ?_
      rw [shift_neg,← norm_neg (x.1-y.1+p.shift k)]
      congr 1
      abel
    exact (h.interior_sep pert ins ins' (Finset.mem_union_left _ outside) ne.symm).trans_le symm
  exact h.interior_sep pert ins inside hy ne

lemma nearby (hv : v ∈ patch (a.R j) false) {z : Plane} (hz : z ∈ support p (ν.2.1 ∪ A))
    (near : ‖z-Y v‖ < 1.4*l j) : z = Y v ∨ ∃ i, Y (v+eu i) = z := by
  obtain ⟨u,hu,d,rfl⟩ := mem_iUnion₂.mp hz
  obtain ⟨y,hy,rfl⟩ := hu.1
  dsimp only at near ⊢
  rw [add_comm (p.shift d)] at near ⊢
  obtain ⟨w,hw,e,_⟩ := h.lift_label pert ins hv hy near
  rw [← e] at near ⊢
  have b := h.field_close pert ((refill_patch.mp hv).trans (Nat.le_succ _)) hw near
  rcases lt_or_eq_of_le b with t|t
  · have eq : w = v := by simp [hex,rad] at t; simp [Prod.ext_iff]; omega
    exact .inl (congrArg Y eq)
  obtain ⟨i,hi⟩ := Rigid.hex_one.mp t
  exact .inr ⟨i,congrArg Y (sub_eq_iff_eq_add'.mp hi).symm⟩

end Source
end Orient.Swap
