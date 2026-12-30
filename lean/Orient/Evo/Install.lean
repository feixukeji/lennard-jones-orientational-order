import Orient.Evo.Period
import Orient.Design.Walls

/-! Conditional addition of a whole block of new binary colours. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete
variable {r : Run} {p : Period} {j : ℕ} {X : Cloud}

def fresh (r : Run) (j : ℕ) :=
  Finset.Ico (if j = 0 then 0 else r.a.topBit (j-1)+1) (r.a.topBit j+1)

def Before (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  r.sectorOK j p X ∧ ∀ x ∈ X, ∀ i ∈ fresh r j, i ∉ x.2

lemma next_before (hb : 1 < r.a.B) (hx : r.sectorOK j p X) : Before r (j+1) p X := by
  refine ⟨⟨hx.1,fun x h => ⟨(hx.2 x h).1,fun k hk =>
    ((hx.2 x h).2 k hk).trans (top_mono hb _)⟩⟩,?_⟩
  intro x h i hi he
  have g := (Finset.mem_Ico.mp hi).1
  simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at g
  exact Nat.not_lt_of_ge ((hx.2 x h).2 i he) g

lemma bit_unit (g : Gates r j) (hp : r.a.minL j ≤ p.L) (hx : r.sectorOK j p X)
    {x} (h : x ∈ X) {k : ℕ} (hk : k ≤ r.a.topBit j) : r.bit p X x k ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hg,hs,_⟩ := (g p hp X hx).2.2.1 x h k hk
  have b := mul_nonneg hg.1 (sub_nonneg.mpr hs.2)
  have u := (mul_le_of_le_one_right hg.1 (sub_le_self 1 hs.1)).trans hg.2
  unfold Run.bit
  split
  · exact ⟨b,u⟩
  · exact ⟨sub_nonneg.mpr u,sub_le_self _ b⟩

private def colour {I : Finset ℕ} (σ : X → I → Bool) (x : X) : Plane × Bits :=
  (x.val.1,x.val.2 ∪ (Finset.univ.filter (fun i => σ x i)).image Subtype.val)

private lemma colour_mem {I : Finset ℕ} (σ : X → I → Bool) (x : X) (i : I)
    (h : i.val ∉ x.val.2) : i.val ∈ (colour σ x).2 ↔ σ x i = true := by
  simp [colour,h]

lemma install_const (hη : 0 < r.a.η) (g : Gates r j) (hp : r.a.minL j ≤ p.L)
    (hx : Before r j p X) {f : Test} {c : ℕ} {a : ℝ≥0∞}
    (hf : ∀ Y, r.sectorOK j p Y → (points Y).val = (points X).val → f Y c = a) :
    install r p j f X c = a := by
  let I := fresh r j
  have hi (i : I) : i.val ≤ r.a.topBit j := Nat.le_of_lt_succ (Finset.mem_Ico.mp i.property).2
  let prob := fun (x : X) (i : I) =>
    r.gate p X x.val.1 i * (1-r.survival p X x.val.1 i)
  let w := fun (x : X) (i : I) (b : Bool) => ENNReal.ofReal (if b then prob x i else 1-prob x i)
  have unit (x : X) (i : I) : ∑ b, w x i b = 1 := by
    obtain ⟨hg,hs,_⟩ := (g p hp X hx.1).2.2.1 _ x.property _ (hi i)
    have b : 0 ≤ prob x i := mul_nonneg hg.1 (sub_nonneg.mpr hs.2)
    have u : prob x i ≤ 1 := (mul_le_of_le_one_right hg.1 (sub_le_self 1 hs.1)).trans hg.2
    rw [Fintype.sum_bool]
    simp only [w,↓reduceIte,Bool.false_eq_true,← ENNReal.ofReal_add b (sub_nonneg.mpr u),
      add_sub_cancel,ENNReal.ofReal_one]
  have norm : ∑ σ : X → I → Bool, ∏ x, ∏ i, w x i (σ x i) = 1 := by
    rw [← Fintype.prod_sum (fun x (v : I → Bool) => ∏ i, w x i (v i))]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [← Fintype.prod_sum (w x)]
    exact Finset.prod_eq_one fun i _ => unit x i
  rw [install]
  change (∑ σ : X → I → Bool, ENNReal.ofReal (∏ x ∈ Finset.univ.image (colour σ),
    ∏ i ∈ I, r.bit p (Finset.univ.image (colour σ)) x i) *
    f (Finset.univ.image (colour σ)) c) = a
  refine Eq.trans ?_ ((congrArg (· * a) norm).trans (one_mul a))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let Y := Finset.univ.image (colour σ)
  have inj : Function.Injective (colour σ) := fun x y e =>
    Subtype.ext (p.separated_proj hη.le hx.1.1 x.property y.property
      (show (colour σ x).1 = (colour σ y).1 from congrArg Prod.fst e))
  have point : (points Y).val = (points X).val := by
    ext a
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨_,Finset.mem_image_of_mem (colour σ) (Finset.mem_univ ⟨x,h⟩),rfl⟩
  have ok : r.sectorOK j p Y := by
    constructor
    · intro y hy z hz ne
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact hx.1.1 x.val x.property u.val u.property (fun e => ne (congrArg _ (Subtype.ext e)))
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨(hx.1.2 _ x.property).1,fun i h => ?_⟩
    rcases Finset.mem_union.mp h with old|new
    · exact (hx.1.2 _ x.property).2 i old
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp new
    exact hi k
  rw [hf _ ok point]
  congr 1
  rw [Finset.prod_image inj.injOn,ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_attach I,← Finset.univ_eq_attach,ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨a,b⟩ := (g p hp X hx.1).2.1 Y ok point.symm _ x.property _ (hi i)
      have e := colour_mem σ x i (hx.2 _ x.property _ i.property)
      change ENNReal.ofReal (r.bit p Y (colour σ x) i) = _
      simp only [Run.bit,e,show (colour σ x).1 = x.val.1 from rfl,← a,← b,w,prob]
    · exact fun i _ => (bit_unit g hp ok (Finset.mem_image_of_mem _ (Finset.mem_univ x)) (hi i)).1
  · exact fun x _ => Finset.prod_nonneg fun i h =>
      (bit_unit g hp ok (Finset.mem_image_of_mem _ (Finset.mem_univ x)) (hi ⟨i,h⟩)).1

end Orient.Evo
