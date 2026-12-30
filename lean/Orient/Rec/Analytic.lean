import Orient.Rec.Star
import Orient.Rec.Deep

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Record
open Concrete Rec

def copies (b : Record) (p : Period) (x : b.Space) (a : b.Label × Lattice) :=
  b.pos x a.1 + p.shift a.2

variable {p : Period} {b : Record} {x y : b.Space}

lemma wrap_copies (i : b.Label × Lattice) : p.wrap (b.copies p x i) = p.wrap (b.pos x i.1) := by
  obtain ⟨v,hv⟩ := (p.wrap_spec (b.pos x i.1)).2
  unfold copies
  conv_lhs => rw [hv,add_assoc,← p.shift_add]
  exact p.wrap_shift (p.wrap_spec _).1 _

lemma sep_copies (p : Period) (x : b.Space) (i : b.Label × Lattice) (z : Plane) :
    sepDist p (b.copies p x i) z = sepDist p (b.pos x i.1) z := by
  rw [← p.sep_wrap,wrap_copies,p.sep_wrap]

lemma range_copies (p : Period) (x : b.Space) :
    range (b.copies p x) = support p (b.placed p x) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    let a := b.particle p x i.1
    have m : a ∈ b.placed p x := by
      rw [placed_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have e : a.1 = p.wrap (b.copies p x i) := wrap_copies i |>.symm
    obtain ⟨t,ht⟩ := (p.wrap_spec (b.copies p x i)).2
    exact mem_iUnion₂.mpr ⟨_,⟨⟨a,m,e⟩,(p.wrap_spec _).1⟩,t,(add_comm _ _).trans ht.symm⟩
  intro hz
  obtain ⟨a,ha,e⟩ := Code.support_wrap hz
  rw [placed_eq] at ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  change p.wrap (b.pos x i) = p.wrap z at e
  obtain ⟨v,hv⟩ := (p.wrap_spec (b.pos x i)).2
  obtain ⟨t,ht⟩ := (p.wrap_spec z).2
  refine ⟨(i,t-v),?_⟩
  change b.pos x i+p.shift (t-v) = _
  rw [p.shift_sub,hv,e]
  exact (show p.wrap z+p.shift v+(p.shift t-p.shift v) = p.wrap z+p.shift t by abel).trans ht.symm

lemma rel_copies {ε : ℝ} (h : b.rel p ε x y) :
    Relative ε (b.copies p x) (b.copies p y) := by
  rintro ⟨i,v⟩ ⟨k,t⟩
  simp only [copies]
  rw [show ∀ z, b.pos z i + p.shift v - (b.pos z k + p.shift t) =
    b.pos z i - b.pos z k + p.shift (v-t) from fun z => by rw [p.shift_sub]; abel]
  rw [show b.pos x i + p.shift v - (b.pos x k + p.shift t) =
    b.pos x i - b.pos x k + p.shift (v-t) by rw [p.shift_sub]; abel]
  rw [add_sub_add_right_eq_sub,show b.pos y i - b.pos y k - (b.pos x i - b.pos x k) =
    b.pos y i-b.pos x i-(b.pos y k-b.pos x k) by abel]
  exact h _ _ _

end Orient.Record
namespace Orient.Rec
open Concrete Code

def StarMargin (a : Params) :=
  a.ε ≤ 1/1000 ∧ ∀ j, 0 < a.tol j ∧ a.tol j ≤ 1/1000 ∧ a.tol j + 5*a.ε ≤ a.analytic

lemma star_margin (w : Window) : ∀ᶠ a in table w, StarMargin a := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have f {k : ℕ} (l : 2 < k) (u : k < 26) := after u (fun h => 10*h 2)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 2 ≠ j)])
  filter_upwards [f (by decide : 2 < 5) (by decide),f (by decide : 2 < 7) (by decide),
    knobs_large (by decide : 2 < 26) 1000] with h he ht hp
  have p : 0 < h 2 := by linarith
  have e := inv_anti₀ (show 0 < 10*h 2 by positivity) he.le
  have t := inv_anti₀ (show 0 < 10*h 2 by positivity) ht.le
  have a := inv_anti₀ (by norm_num : (0:ℝ) < 1000) hp.le
  rw [mul_inv_rev] at e t
  have t' : 0 < (h 7)⁻¹ := inv_pos.mpr (by linarith)
  refine .of_forall fun β x _ => ⟨show (h 5)⁻¹ ≤ 1/1000 by linarith,fun j => ?_⟩
  simp only [Params.tol,sample,settings]
  have d : 1/(j+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have m := mul_le_mul_of_nonneg_left d t'.le
  have n := mul_nonneg t'.le (show 0 ≤ 1/(j+1:ℝ) by positivity)
  exact ⟨by linarith,by linarith,by linarith⟩

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {b : Record}

lemma original_stars (hx : r.admissible j p X) (hk : b.K = fixed r j p X)
    (hp : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    (hc : b.fixed+b.free = X.card) (hη : 0 < r.a.η)
    (hb : b.placed p b.lift = X.image (fun x => (x.1,∅))) (i : Fin b.free)
    {z} (hz : z ∈ support p X)
    (hd : sepDist p z (b.lift i) ≤ (3*r.a.buffer+20)*r.spacing j) :
    Good (r.spacing j) (r.a.tol j) (support p X) z := by
  have ct : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [hb,hc]
    exact Finset.card_image_of_injOn fun _ ha _ hc e => fst_inj hη hx.2.2.2.2 ha hc (Prod.mk.inj e).1
  have m : b.particle p b.lift (.inr i) ∈ b.placed p b.lift := by
    rw [Record.placed_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [hb] at m
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp m
  have e : a.1 = p.wrap (b.lift i) := (Prod.mk.inj he).1
  apply unwrapped_good hz
  obtain ⟨v,hv,ev⟩ := support_wrap hz
  rw [← ev]
  by_contra bad
  have t : a.1 ∈ b.K := by
    rw [hk]
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ ha,v.1,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hv,bad⟩),?_⟩)
    rw [e,ev,p.sep_wrap,p.sep_symm]
    exact hd
  rw [hp,e] at t
  obtain ⟨k,_,eq⟩ := Finset.mem_image.mp t
  exact Sum.inl_ne_inr (Record.injective_of_card ct (a₁ := .inl k) (a₂ := .inr i) (Prod.ext eq rfl))

theorem analytic_stars (hx : r.admissible j p X) (hk : b.K = fixed r j p X)
    (hp : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    (hc : b.fixed+b.free = X.card) (hη : 0 < r.a.η)
    (hb : b.placed p b.lift = X.image (fun x => (x.1,∅)))
    (mar : StarMargin r.a) {y : b.Space} (rel : b.rel p r.a.ε b.lift y) :
    ∀ i, ∀ x ∈ b.placed p y, sepDist p x.1 (y i) ≤ r.a.buffer * r.spacing j →
      Good (r.spacing j) r.a.analytic (support p (b.placed p y)) x.1 := by
  intro i x hx' hdist
  obtain ⟨ep,q⟩ := mar
  obtain ⟨qp,qs,qt⟩ := q j
  have mem : x.1 ∈ support p (b.placed p y) := by
    have a := hx'
    rw [Record.placed_eq] at a
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp a
    exact mem_iUnion₂.mpr ⟨_,⟨⟨_,hx',rfl⟩,(p.wrap_spec _).1⟩,0,by simp⟩
  rw [← Record.range_copies] at mem ⊢
  obtain ⟨a,ea⟩ := mem
  rw [← ea] at hdist ⊢
  rw [Record.sep_copies] at hdist
  have low := Record.rel_lower rel (by linarith) a.1 (.inr i)
  let z := b.copies p b.lift a
  have t : sepDist p z (b.lift i) ≤ 2*r.a.buffer*r.spacing j := by
    unfold z
    rw [Record.sep_copies]
    change (1-r.a.ε)*sepDist p (b.pos b.lift a.1) (b.lift i) ≤ sepDist p (b.pos y a.1) (y i) at low
    linarith [mul_le_mul_of_nonneg_right (show r.a.ε ≤ 1/2 by linarith)
      (p.sep_nonneg (b.pos b.lift a.1) (b.lift i))]
  have src : range (b.copies p b.lift) = support p X := by
    rw [Record.range_copies,hb]
    have e : points (X.image fun x => (x.1,(∅:Bits))) = points X := by
      apply Subtype.ext
      simp [points,Finset.coe_image,image_image]
    rw [support,e]; rfl
  have hl := spacing_pos hx
  have q' := mul_nonneg (Nat.cast_nonneg (α := ℝ) r.a.buffer) hl.le
  apply (Record.rel_copies rel).star ep qp qs qt hl
  · rw [src]
    exact original_stars hx hk hp hc hη hb i (src ▸ mem_range_self a) (by
      change sepDist p z _ ≤ _; linarith)
  rw [src]
  intro w hw hn
  apply original_stars hx hk hp hc hη hb i hw
  exact (p.sep_triangle w z _).trans (by
    have e : sepDist p w z ≤ 13/10*r.spacing j := (p.sep_le_norm _ _).trans hn.2
    linarith)

end Orient.Rec
