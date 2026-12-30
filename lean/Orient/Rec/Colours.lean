import Orient.Rec.Entropy
import Orient.Rec.Packing
import Orient.Design.Walls

/-! Put the compatible assignments on one finite alphabet at fixed
positions. The product is evaluated with the original gates; Gates
guarantees that these remain the gates of the recoloured cloud. -/
noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec

abbrev BitIndex (X : Cloud) (n : ℕ) := X × Fin n
def paint (X : Cloud) {n : ℕ} (σ : BitIndex X n → Bool) (a : X) : Plane × Bits :=
  (a.val.1,(Finset.univ.filter fun k => σ (a,k)).image Fin.val)

def coloured (X : Cloud) {n : ℕ} (σ : BitIndex X n → Bool) :=
  Finset.univ.image (paint X σ)

def chance (r : Run) (p : Period) (X : Cloud) {n : ℕ} (i : BitIndex X n) :=
  r.gate p X i.1.val.1 i.2.val * (1-r.survival p X i.1.val.1 i.2.val)

def wallCost (r : Run) (p : Period) (X : Cloud) {n : ℕ} (i : BitIndex X n) :=
  ((r.args p X i.1.val.1 i.2.val).map (fun z => (wall z).toReal)).sum

variable {r : Run} {p : Period} {X : Cloud} {j : ℕ}

lemma painted_points {n : ℕ} (σ : BitIndex X n → Bool) :
    (points (coloured X σ)).val = (points X).val := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_,y.property,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,Finset.mem_image_of_mem (paint X σ) (Finset.mem_univ (⟨a,ha⟩ : X)),rfl⟩

lemma painted_sector (hx : r.sectorOK j p X) (σ : BitIndex X (r.a.topBit j+1) → Bool) :
    r.sectorOK j p (coloured X σ) := by
  constructor
  · intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact hx.1 x.val x.property y.val y.property (fun e => ne (congrArg _ (Subtype.ext e)))
  intro a ha
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨(hx.2 x.val x.property).1,fun k hk => ?_⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
  exact Nat.le_of_lt_succ i.isLt

lemma chance_bounds (hx : r.sectorOK j p X) (hg : Gates r j) (hp : r.a.minL j ≤ p.L)
    (i : BitIndex X (r.a.topBit j+1)) : chance r p X i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a,b,_⟩ := (hg p hp X hx).2.2.1 _ i.1.property i.2.val (Nat.le_of_lt_succ i.2.isLt)
  exact ⟨mul_nonneg a.1 (sub_nonneg.mpr b.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr b.2) a.2).trans (sub_le_self _ b.1)⟩

lemma painted_law (hx : r.sectorOK j p X) (hg : Gates r j) (hp : r.a.minL j ≤ p.L)
    (hη : 0 < r.a.η) (σ : BitIndex X (r.a.topBit j+1) → Bool) :
    r.bits j p (coloured X σ) (coloured X σ) = bitLaw (chance r p X) σ := by
  have inj : Function.Injective (paint X σ) := fun a b e =>
    Subtype.ext (fst_inj hη hx.1 a.property b.property (Prod.mk.inj e).1)
  rw [Run.bits,coloured,Finset.prod_image inj.injOn,bitLaw,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨a,b⟩ := (hg p hp X hx).2.1 _ (painted_sector hx σ) (painted_points σ).symm
    x.val x.property k.val (Nat.le_of_lt_succ k.isLt)
  have e : k.val ∈ (paint X σ x).2 ↔ σ (x,k) = true := by
    change k.val ∈ Finset.image Fin.val _ ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨l,hl,t⟩
      have := Fin.ext t
      subst l
      exact (Finset.mem_filter.mp hl).2
    intro t
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,rfl⟩
  rw [Run.bit,prob,chance]
  dsimp only
  simp only [e,show (paint X σ x).1 = x.val.1 from rfl,a,b,coloured]

theorem colour_entropy (hx : r.sectorOK j p X) (hg : Gates r j) (hp : r.a.minL j ≤ p.L)
    (hη : 0 < r.a.η) {s : Finset (BitIndex X (r.a.topBit j+1) → Bool)}
    {Z : Finset (BitIndex X (r.a.topBit j+1))} {q : (BitIndex X (r.a.topBit j+1) → Bool) → ℝ}
    (hz : ∀ σ ∈ s, ∀ i ∈ Z, σ i = false)
    (walls : ∀ i ∈ Z, r.gate p X i.1.val.1 i.2.val = 1 ∧
      ∀ z ∈ r.args p X i.1.val.1 i.2.val, z < 1)
    (hq : ∀ σ ∈ s, 0 < q σ)
    (hf : ∀ σ ∈ s, 0 < r.bits j p (coloured X σ) (coloured X σ))
    (hs : ∑ σ ∈ s, q σ = 1) :
    -(∑ σ ∈ s, q σ * log (q σ)) +
      ∑ σ ∈ s, q σ * log (r.bits j p (coloured X σ) (coloured X σ)) ≤
      -∑ i ∈ Z, wallCost r p X i := by
  simp_rw [painted_law hx hg hp hη] at hf ⊢
  refine bit_entropy (chance_bounds hx hg hp) hz ?_ hq hf hs
  intro i hi
  obtain ⟨g,h⟩ := walls _ hi
  rw [chance,g,one_mul,sub_sub_cancel,Run.survival]
  exact wall_log _ h

end Orient.Rec
