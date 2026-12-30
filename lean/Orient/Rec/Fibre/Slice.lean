import Orient.Rec.Fibre.Clear

/-! Pull a hexagon out of an inverse chart using its oriented edges.
Only the interior vertices need a complete star in the chart. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

lemma next_index (i k : Fin 6) (e : hex (eu k-eu i) = 1)
    (t : 0 < Local.cross (Rigid.T (eu i)) (Rigid.T (eu k))) : k = i+1 := by
  have c : ∀ i k : Fin 6, hex (eu k-eu i) = 1 → k = i+1 ∨ i = k+1 := by decide
  rcases c i k e with u|rfl
  · exact u
  rw [Rigid.unit_next] at t
  have h (v : Plane) : Local.cross (rot6 v) v ≤ 0 := by
    rw [Local.cross,rot6_apply0,rot6_apply1]
    linarith [mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg (v 0)),
      mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg (v 1))]
  exact (t.not_ge (h _)).elim

structure Slice (S D : Set Plane) (ℓ q : ℝ) (v : Plane → Lattice) : Prop where
  pos : 0 < ℓ
  small : q ≤ 1/1000
  good : ∀ x ∈ D, Good ℓ q S x
  inj : InjOn v D
  edges : ∀ x ∈ D, ∀ y ∈ D, near ℓ x y ↔ hex (v y-v x) = 1
  ori : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, near ℓ x y → near ℓ x z → near ℓ y z →
    0 < Local.cross (y-x) (z-x) → 0 < Local.cross (Rigid.T (v y-v x)) (Rigid.T (v z-v x))

namespace Slice
variable {S D : Set Plane} {ℓ q : ℝ} {v : Plane → Lattice} (h : Slice S D ℓ q v)
include h

lemma indices {x} (hx : x ∈ D) (all : ∀ y ∈ S, near ℓ x y → y ∈ D) :
    ∃ f : Fin 6 → Plane, Cyclic ℓ q S x f ∧ (∀ i, f i ∈ D) ∧
      ∀ i, v (f i) = v x + eu i := by
  obtain ⟨f,hi,m,a,t⟩ := (h.good _ hx).2
  have fm (i) := all _ (m i).1 (m i).2
  choose k hk using fun i => Rigid.hex_one.mp ((h.edges _ hx _ (fm i)).mp (m i).2)
  have st (i) : k (i+1) = k i + 1 := by
    have e : near ℓ (f i) (f (i+1)) := by
      have z := abs_le.mp (err_len h.pos (t i).2.1)
      refine ⟨?_,by linarith [mul_le_mul_of_nonneg_right h.small h.pos.le,h.pos]⟩
      intro eq
      rw [eq,sub_self,norm_zero] at z
      linarith [mul_le_mul_of_nonneg_right h.small h.pos.le,h.pos]
    have u := h.ori _ hx _ (fm i) _ (fm (i+1)) (m i).2 (m (i+1)).2 e (t i).2.2
    rw [hk,hk] at u
    apply next_index _ _ _ u
    rw [← hk,← hk,sub_sub_sub_cancel_right]
    exact (h.edges _ (fm i) _ (fm (i+1))).mp e
  have rot (i) : k i = k 0 + i := by
    have a : k 1 = k 0 + 1 := st 0
    have b : k 2 = k 1 + 1 := st 1
    have c : k 3 = k 2 + 1 := st 2
    have d : k 4 = k 3 + 1 := st 3
    have e : k 5 = k 4 + 1 := st 4
    fin_cases i <;> norm_num <;> omega
  refine ⟨fun i => f (i-k 0),⟨fun y hy hn => ?_,fun i => ?_⟩,fun _ => fm _,fun i => ?_⟩
  · obtain ⟨i,rfl⟩ := a y hy hn
    exact ⟨i+k 0,by simp⟩
  · dsimp only
    rw [show i+1-k 0 = i-k 0+1 by abel]
    exact t _
  have e := hk (i-k 0)
  rw [rot (i-k 0),add_sub_cancel] at e
  exact (sub_eq_iff_eq_add'.mp e)

lemma cyclic {x} (hx : x ∈ D) (all : ∀ y ∈ S, near ℓ x y → y ∈ D)
    {f : Fin 6 → Plane} (m : ∀ i, f i ∈ D) (e : ∀ i, v (f i) = v x + eu i) :
    Cyclic ℓ q S x f := by
  obtain ⟨g,c,mg,eg⟩ := h.indices hx all
  have eq : f = g := funext fun i => h.inj (m i) (mg i) ((e i).trans (eg i).symm)
  exact eq.symm ▸ c

lemma gate {x : Plane} {s : ℕ} (hx : x ∈ D)
    (inner : ∀ y ∈ S, ‖y-x‖ ≤ 1.3*ℓ*(4*(s:ℝ)+1) → y ∈ D)
    {l τ} (d : Frozen ℓ l q τ) :
    gateOn S l τ x s = 1 ∧
    ∃ X ∈ placements S x s, factor S l τ s X = 1 ∧
      ∀ i ∈ ball (4*s+1), X i ∈ D ∧ v (X i) = v x+i ∧ ‖X i-x‖ ≤ 1.3*ℓ*hex i := by
  have hl := h.pos
  have inside {y} (a : ‖y-x‖ ≤ 1.3*ℓ*(4*(s:ℝ))) {z} (m : z ∈ S) (e : near ℓ y z) :
      z ∈ D := by
    apply inner _ m
    exact (norm_sub_le_norm_sub_add_norm_sub z y x).trans (by linarith [e.2])
  have hit (i : Lattice) (hi : i ∈ ball (4*s+1)) :
      ∃ y ∈ D, v y = v x+i ∧ ‖y-x‖ ≤ 1.3*ℓ*hex i := by
    rw [in_ball] at hi
    generalize he : hex i = n at hi ⊢
    induction n generalizing i with
    | zero =>
      rw [hex_zero he]
      exact ⟨x,hx,by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,k,rfl⟩ := predecessor he
      have ew : hex w = n := by
        have e := hex_add w (eu k)
        rw [he,Rigid.hex_one.mpr (show ∃ i, eu k = eu i from ⟨_,rfl⟩)] at e
        have := in_ball.mp hw
        omega
      obtain ⟨y,my,ey,ly⟩ := ih w ew (by omega)
      have a : ‖y-x‖ ≤ 1.3*ℓ*(4*(s:ℝ)) := ly.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n ≤ 4*s)) (by positivity))
      obtain ⟨f,_,m,e⟩ := h.indices my (fun _ => inside a)
      have u : near ℓ y (f k) := (h.edges _ my _ (m k)).mpr (by
        rw [e,add_sub_cancel_left]; exact Rigid.hex_one.mpr ⟨_,rfl⟩)
      refine ⟨_,m k,by rw [e,ey,add_assoc],?_⟩
      rw [Nat.cast_succ]
      exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (by linarith [u.2])
  let X := fun i => if hi : i ∈ ball (4*s+1) then (hit i hi).choose else 0
  have spec (i) (hi : i ∈ ball (4*s+1)) :
      X i ∈ D ∧ v (X i) = v x+i ∧ ‖X i-x‖ ≤ 1.3*ℓ*hex i := by
    rw [show X i = (hit i hi).choose from dite_eq_left hi]
    exact (hit i hi).choose_spec
  have mem : X ∈ placements S x s := by
    have a := spec 0 (zero_mem _)
    exact ⟨h.inj a.1 hx (by rw [a.2.1,add_zero]),fun i hi k hk e =>
      add_left_cancel (((spec i hi).2.1).symm.trans ((congrArg v e).trans (spec k hk).2.1)),
      fun _ hi => (h.good _ (spec _ hi).1).1,fun i hi => dite_eq_right hi⟩
  have fg (a) : factor S l τ s (X ∘ turn a false) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    let w := turn a false i
    have mw : w ∈ ball (4*s) := (turn_mem _ _).mpr hi
    have m := spec w (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp mw)))
    have b : ‖X w-x‖ ≤ 1.3*ℓ*(4*(s:ℝ)) := m.2.2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast in_ball.mp mw) (by positivity))
    have sub (y) (my : y ∈ S) (ny : near ℓ (X w) y) := inside b my ny
    have c : Cyclic ℓ q S (X w) (fan X w) := h.cyclic m.1 sub
      (fun k => (spec _ (step_mem mw k)).1) (fun k => by
        rw [fan,(spec _ (step_mem mw k)).2.1,m.2.1,add_assoc])
    apply star_one d (h.good _ m.1) (fun y my ny => h.good _ (sub _ my ny))
    change Cyclic ℓ q S (X w) (fan (X ∘ turn a false) i)
    have eq (k) : fan (X ∘ turn a false) i k = fan X w (a+k) := by
      simp only [fan,w,Function.comp_apply,turn_add,turn_eu]
    constructor
    · intro y my ny
      obtain ⟨k,e⟩ := c.1 y my ny
      exact ⟨k-a,by rw [eq,add_sub_cancel,e]⟩
    intro k
    rw [eq,eq,← add_assoc]
    exact c.2 _
  exact ⟨gate_one d.positive d.tau d.small mem fg,X,mem,
    by simpa [Function.comp_def,turn_id] using fg 0,spec⟩

end Slice
end Orient.Rec.Fibre
