import Order.Triads
import Order.Similarity

/-! Normalized coordinates for the lifted configuration. -/
open LJ LJ.Local Set
open scoped Classical
noncomputable section
namespace Orient.Faces

abbrev Atom (Y : Cloud) := Y × (ℤ × ℤ)
def phys {Y : Cloud} (p : Period) (a : Atom Y) := a.1.val.1 + p.shift a.2
def pos {Y : Cloud} (p : Period) (ℓ M : ℝ) (a : Atom Y) :=
  coordinates p ℓ Y a.1 + triPoint M a.2

def relabel {Y : Cloud} (p : Period) (a b c : Atom Y) : Triple :=
  (a.1.val,phys p b - p.shift a.2,phys p c - p.shift a.2)

def piece (p : Period) (ℓ M : ℝ) (t : Triple) : Set Plane :=
  ⋃ d : ℤ × ℤ, {z : Plane | ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧
    z - (unitCoord p.angle ℓ t.1.1 + triPoint M d) =
      A • unitCoord p.angle ℓ (t.2.1 - t.1.1) + B • unitCoord p.angle ℓ (t.2.2 - t.1.1)}

variable {p : Period} {Y : Cloud} {ℓ q M : ℝ}
lemma norm_unit (θ : ℝ) (hl : 0 < ℓ) (x : Plane) :
    ‖unitCoord θ ℓ x‖ = ‖x‖ / ℓ := by
  rw [unitCoord,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,
    LinearIsometryEquiv.norm_map,div_eq_inv_mul]

lemma unit_sub (θ ℓ : ℝ) (x y : Plane) :
    unitCoord θ ℓ (x-y) = unitCoord θ ℓ x - unitCoord θ ℓ y := by
  simp only [unitCoord,map_sub,smul_sub]

lemma unit_phys (hl : 0 < ℓ) (hp : p.L = M*ℓ) (a : Atom Y) :
    unitCoord p.angle ℓ (phys p a) = pos p ℓ M a := by
  rw [phys,unitCoord,map_add,Period.shift,LinearIsometryEquiv.symm_apply_apply,
    smul_add,triPoint_smul p.L,hp,mul_comm M,mul_smul,inv_smul_smul₀ hl.ne',
    pos,triPoint_smul M]
  rfl

lemma phys_mem (dom : ∀ i ∈ Y, i.1 ∈ p.domain) (a : Atom Y) :
    phys p a ∈ (p.lift (points Y)).val := by
  rw [phys,p.mem_lift,p.fold_add,p.fold_id (dom _ a.1.property)]
  exact ⟨_,a.1.property,rfl⟩

lemma root_mem (dom : ∀ i ∈ Y, i.1 ∈ p.domain) (a : Y) :
    a.val.1 ∈ (p.lift (points Y)).val := by
  simpa [phys] using phys_mem dom (a,0)

lemma unit_image (hl : 0 < ℓ) (hp : p.L = M*ℓ) (dom : ∀ i ∈ Y, i.1 ∈ p.domain) :
    unitCoord p.angle ℓ '' (p.lift (points Y)).val = range (pos (Y := Y) p ℓ M) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,⟨⟨i,hi,rfl⟩,_⟩,v,rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨(⟨i,hi⟩,v),by rw [← unit_phys hl hp,phys,add_comm]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,phys_mem dom a,unit_phys hl hp a⟩

lemma periodic_good {x : Plane} (h : Good ℓ q (p.lift (points Y)).val x)
    (v : ℤ × ℤ) : Good ℓ q (p.lift (points Y)).val (x-p.shift v) := by
  let S := p.lift (points Y)
  have tr (y : Plane) (u : ℤ × ℤ) : y + p.shift u ∈ S.val ↔ y ∈ S.val := by
    unfold S
    rw [p.mem_lift,p.fold_add,p.mem_lift]
  have sub (y : Plane) : y - p.shift v ∈ S.val ↔ y ∈ S.val := by
    simpa only [p.shift_neg,sub_eq_add_neg] using tr y (-v)
  obtain ⟨hx,w,hw,hm,ha,hb⟩ := h
  refine ⟨(sub x).mpr hx,fun i => w i - p.shift v,
    fun _ _ h => hw (sub_left_inj.mp h),fun i => ⟨(sub _).mpr (hm i).1,?_⟩,?_,?_⟩
  · simpa [near] using (hm i).2
  · intro y hy h
    have k : near ℓ x (y+p.shift v) := by
      have e : near ℓ ((x-p.shift v)+p.shift v) (y+p.shift v) := by
        simpa only [near,ne_eq,add_left_inj,add_sub_add_right_eq_sub] using h
      simpa using e
    obtain ⟨i,e⟩ := ha _ ((tr y v).mpr hy) k
    exact ⟨i,by simp only [e,add_sub_cancel_right]⟩
  · simpa using hb

lemma short_edge {a b : Atom Y} (hl : 0 < ℓ) (hp : p.L = M*ℓ) (hq : q ≤ 1/100)
    (he : |‖pos p ℓ M b-pos p ℓ M a‖^2 - 1| ≤ q) :
    near ℓ (phys p a) (phys p b) := by
  rw [← unit_phys hl hp,← unit_phys hl hp,← unit_sub,norm_unit p.angle hl] at he
  constructor
  · intro e
    rw [e,sub_self,norm_zero,zero_div] at he
    norm_num at he
    linarith
  · apply (div_le_iff₀ hl).mp
    exact le_of_sq_le_sq (by linarith [(abs_le.mp he).2]) (by norm_num)

lemma relabel_valid {a b c : Atom Y}
    (ha : Good ℓ q (p.lift (points Y)).val (phys p a))
    (hb : Good ℓ q (p.lift (points Y)).val (phys p b))
    (hc : Good ℓ q (p.lift (points Y)).val (phys p c))
    (ab : near ℓ (phys p a) (phys p b)) (ac : near ℓ (phys p a) (phys p c))
    (bc : near ℓ (phys p b) (phys p c)) :
    valid ℓ q (p.lift (points Y)) (relabel p a b c).1.1
      (relabel p a b c).2.1 (relabel p a b c).2.2 := by
  have shift {x y : Plane} (h : near ℓ x y) : near ℓ (x-p.shift a.2) (y-p.shift a.2) := by
    simpa [near] using h
  have ea : phys p a - p.shift a.2 = a.1.val.1 := add_sub_cancel_right _ _
  exact ⟨ea ▸ periodic_good ha a.2,periodic_good hb a.2,periodic_good hc a.2,
    ea ▸ shift ab,ea ▸ shift ac,shift bc⟩

lemma relabel_piece {a b c : Atom Y} {z : Plane}
    (hl : 0 < ℓ) (hp : p.L = M*ℓ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : A+B ≤ 1)
    (hz : z - pos p ℓ M a =
      A • (pos p ℓ M b-pos p ℓ M a) + B • (pos p ℓ M c-pos p ℓ M a)) :
    z ∈ piece p ℓ M (relabel p a b c) := by
  refine mem_iUnion.mpr ⟨a.2,A,B,hA,hB,hs,?_⟩
  have sub (d : Atom Y) : unitCoord p.angle ℓ (phys p d - p.shift a.2 - a.1.val.1) =
      pos p ℓ M d - pos p ℓ M a := by
    rw [show phys p d - p.shift a.2 - a.1.val.1 = phys p d - phys p a by unfold phys; abel,
      unit_sub,unit_phys hl hp,unit_phys hl hp]
  dsimp only [relabel]
  rw [sub,sub]
  exact hz

private lemma near_flip {x y : Plane} (h : near ℓ x y) : near ℓ y x :=
  ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩

private lemma from_base {a b c : Atom Y} {R : ℝ} {z : Plane}
    (hl : 0 < ℓ) (hp : p.L = M*ℓ) (hR : ∀ i ∈ Y, ‖i.1‖ + 13/10*ℓ ≤ R)
    (ha : Good ℓ q (p.lift (points Y)).val (phys p a))
    (hb : Good ℓ q (p.lift (points Y)).val (phys p b))
    (hc : Good ℓ q (p.lift (points Y)).val (phys p c))
    (ab : near ℓ (phys p a) (phys p b)) (ac : near ℓ (phys p a) (phys p c))
    (bc : near ℓ (phys p b) (phys p c))
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : A+B+C = 1)
    (hz : z = A • pos p ℓ M a + B • pos p ℓ M b + C • pos p ℓ M c) :
    relabel p a b c ∈ list ℓ q (p.lift (points Y)) Y R ∧
      z ∈ piece p ℓ M (relabel p a b c) := by
  refine ⟨(triple_mem hR _).mpr ⟨a.1.property,relabel_valid ha hb hc ab ac bc⟩,
    relabel_piece hl hp hB hC (by linarith) ?_⟩
  rw [hz,show A = 1-B-C by linarith]
  module

private lemma pack {α : Type} {s : Finset α} {P : α → Prop} {a b c d e f : α}
    (ha : a ∈ s ∧ P a) (hb : b ∈ s ∧ P b) (hc : c ∈ s ∧ P c)
    (hd : d ∈ s ∧ P d) (he : e ∈ s ∧ P e) (hf : f ∈ s ∧ P f)
    (card : ({a,b,c,d,e,f} : Finset α).card = 6) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = 6 ∧ ∀ i ∈ t, P i := by
  have aux : ∀ i ∈ ({a,b,c,d,e,f} : Finset α), i ∈ s ∧ P i := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact ⟨_,fun _ h => (aux _ h).1,card,fun i h => (aux i h).2⟩

set_option maxHeartbeats 1500000 in
lemma six_pieces {a b c : Atom Y} {R : ℝ} {z : Plane}
    (hl : 0 < ℓ) (hp : p.L = M*ℓ) (hR : ∀ i ∈ Y, ‖i.1‖ + 13/10*ℓ ≤ R)
    (ha : Good ℓ q (p.lift (points Y)).val (phys p a))
    (hb : Good ℓ q (p.lift (points Y)).val (phys p b))
    (hc : Good ℓ q (p.lift (points Y)).val (phys p c))
    (ab : near ℓ (phys p a) (phys p b)) (ac : near ℓ (phys p a) (phys p c))
    (bc : near ℓ (phys p b) (phys p c))
    (dab : a.1 ≠ b.1) (dac : a.1 ≠ c.1) (dbc : b.1 ≠ c.1)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : B+C ≤ 1)
    (hz : z - pos p ℓ M a =
      B • (pos p ℓ M b-pos p ℓ M a) + C • (pos p ℓ M c-pos p ℓ M a)) :
    ∃ t : Finset Triple, t ⊆ list ℓ q (p.lift (points Y)) Y R ∧ t.card = 6 ∧
      ∀ i ∈ t, z ∈ piece p ℓ M i := by
  let A := 1-B-C
  have hA : 0 ≤ A := by unfold A; linarith
  have s : A+B+C = 1 := by unfold A; ring
  have e : z = A • pos p ℓ M a + B • pos p ℓ M b + C • pos p ℓ M c := by
    rw [sub_eq_iff_eq_add.mp hz]
    unfold A
    module
  have swap (a b c : Atom Y) (d : near ℓ (phys p b) (phys p c)) :
      relabel p a b c ≠ relabel p a c b := by
    intro he
    exact d.1 (sub_left_inj.mp (congrArg (fun t : Triple => t.2.1) he.symm))
  have hcard := six _ _ _ _ _ _ (swap a b c bc) (swap b a c ac) (swap c a b ab)
    (key := fun t : Triple => t.1) rfl rfl rfl (fun e => dab (Subtype.ext e))
    (fun e => dac (Subtype.ext e)) (fun e => dbc (Subtype.ext e))
  refine pack (P := fun t => z ∈ piece p ℓ M t) ?_ ?_ ?_ ?_ ?_ ?_ hcard
  · exact from_base hl hp hR ha hb hc ab ac bc hA hB hC s e
  · exact from_base (z := z) hl hp hR ha hc hb ac ab (near_flip bc) hA hC hB
      (by linarith only [s]) (by rw [e]; abel)
  · exact from_base (z := z) hl hp hR hb ha hc (near_flip ab) bc ac hB hA hC
      (by linarith only [s]) (by rw [e]; abel)
  · exact from_base (z := z) hl hp hR hb hc ha bc (near_flip ab) (near_flip ac) hB hC hA
      (by linarith only [s]) (by rw [e]; abel)
  · exact from_base (z := z) hl hp hR hc ha hb (near_flip ac) (near_flip bc) ab hC hA hB
      (by linarith only [s]) (by rw [e]; abel)
  · exact from_base (z := z) hl hp hR hc hb ha (near_flip bc) (near_flip ac) (near_flip ab) hC hB hA
      (by linarith only [s]) (by rw [e]; abel)

end Orient.Faces
