import Orient.Evo.Dyn.Marked

/-! Disintegrating counting measure on a word at an arbitrary cut, including
the cut at zero for the initial thinned law. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {n k K : ℕ} {x : Fin n → Plane}

abbrev Block (k K : ℕ) := ↥(Finset.Ico k K)

def join (_h : k ≤ K) (w : Word k) (v : Block k K → Bool) : Word K :=
  fun i => if l : i.val < k then w ⟨i,l⟩
    else v ⟨i,Finset.mem_Ico.mpr ⟨le_of_not_gt l,i.isLt⟩⟩

def words (n : ℕ) (h : k ≤ K) :
    ((Fin n → Word k) × (Fin n → Block k K → Bool)) ≃ (Fin n → Word K) where
  toFun z i := join h (z.1 i) (z.2 i)
  invFun w := (fun i j => w i (j.castLE h),fun i j => w i ⟨j,(Finset.mem_Ico.mp j.property).2⟩)
  left_inv z := by
    apply Prod.ext
    · funext i j
      simp [join,j.isLt]
    funext i j
    simp [join,not_lt.mpr (Finset.mem_Ico.mp j.property).1]
  right_inv w := by
    funext i j
    simp only [join]
    split <;> rfl

lemma mem_bits {w : Word k} {i : ℕ} : i ∈ bits w ↔ ∃ h : i < k, w ⟨i,h⟩ = true := by
  simp only [bits,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨a,h,e⟩ => e ▸ ⟨a.isLt,h⟩,fun ⟨l,h⟩ => ⟨⟨i,l⟩,h,rfl⟩⟩

lemma join_bits (h : k ≤ K) (w : Word k) (v : Block k K → Bool) :
    bits (join h w v) =
      bits w ∪ (Finset.univ.filter fun i => v i).image Subtype.val := by
  ext i
  simp only [mem_bits,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and]
  by_cases hi : i < k
  · have lt := hi.trans_le h
    simp only [join,hi,lt,↓reduceDIte]
    exact or_iff_left (by rintro ⟨j,_,rfl⟩; exact hi.not_ge (Finset.mem_Ico.mp j.property).1) |>.symm
  constructor
  · rintro ⟨d,hd⟩
    exact Or.inr ⟨⟨i,Finset.mem_Ico.mpr ⟨le_of_not_gt hi,d⟩⟩,by simpa [join,hi] using hd,rfl⟩
  rintro (⟨l,_⟩|⟨j,t,rfl⟩)
  · contradiction
  exact ⟨(Finset.mem_Ico.mp j.property).2,by simpa [join,hi]⟩

def tagged (x : Fin n → Plane) (w : Fin n → Word k) (i : Fin n) := (x i,bits (w i))

lemma tagged_inj (hx : Function.Injective x) (w : Fin n → Word k) :
    Function.Injective (tagged x w) := fun _ _ e => hx (congrArg Prod.fst e)

def enumerate (hx : Function.Injective x) (w : Fin n → Word k) : Fin n ≃ ↥(marks x w) :=
  Equiv.ofBijective (fun i => ⟨tagged x w i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ e => tagged_inj hx w (congrArg Subtype.val e),by
      rintro ⟨z,hz⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨i,rfl⟩⟩

def added (X : Cloud) (I : Finset ℕ) (σ : X → I → Bool) : Cloud :=
  Finset.univ.image fun y : X =>
    (y.val.1,y.val.2 ∪ (Finset.univ.filter fun i => σ y i).image Subtype.val)

lemma added_eq (hx : Function.Injective x) (h : k ≤ K) (w : Fin n → Word k)
    (σ : marks x w → Block k K → Bool) :
    added (marks x w) (Finset.Ico k K) σ =
      marks x (words n h (w,σ ∘ enumerate hx w)) := by
  let X := marks x w
  let F := fun y : X => (y.val.1,y.val.2 ∪ (Finset.univ.filter fun i => σ y i).image Subtype.val)
  change Finset.univ.image F = _
  have e (i : Fin n) : F (enumerate hx w i) =
      (x i,bits (words n h (w,σ ∘ enumerate hx w) i)) :=
    Prod.ext rfl (join_bits h _ _).symm
  ext z
  simp only [marks,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨i,rfl⟩ := (enumerate hx w).surjective y
    exact ⟨i,(e i).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,e i⟩

def addLaw (I : Finset ℕ) (q f : Cloud → ℝ≥0∞) (X : Cloud) :=
  ∑ σ : X → I → Bool, q (added X I σ) * f (added X I σ)

lemma split_colours (hx : Function.Injective x) (h : k ≤ K) (q f W V : Cloud → ℝ≥0∞)
    (factor : ∀ (w : Fin n → Word k) (v : Fin n → Block k K → Bool),
      let Y := marks x (words n h (w,v))
      W (marks x w) * q Y = V Y) :
    Dyn.total k (fun X => W X * addLaw (Finset.Ico k K) q f X) x =
      Dyn.total K (fun Y => V Y * f Y) x := by
  unfold Dyn.total
  rw [← Equiv.sum_comp (words n h),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only
  rw [addLaw,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr (enumerate hx w).symm (Equiv.refl _))
  intro σ
  rw [added_eq hx h w σ,← mul_assoc,factor]
  rfl

def Domain (p : Period) (X : Cloud) := ∀ z ∈ X, z.1 ∈ p.domain

lemma integrate_colours (p : Period) (h : k ≤ K) (q f W V : Cloud → ℝ≥0∞)
    (factor : ∀ (n : ℕ) (x : Fin n → Plane), Function.Injective x → (∀ i, x i ∈ p.domain) →
      ∀ (w : Fin n → Word k) (v : Fin n → Block k K → Bool),
        let Y := marks x (words n h (w,v))
        W (marks x w) * q Y = V Y) :
    integrate k p.domain (fun X => W X * addLaw (Finset.Ico k K) q f X) =
      integrate K p.domain (fun X => V X * f X) := by
  refine tsum_congr fun n => congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (ae_injective n),
    ae_restrict_mem (LJ.Exp.measurableSet_lb (Fin n) p.domain_measurable)] with x hx m
  exact split_colours hx h q f W V (factor n x hx (LJ.Exp.mem_lb.mp m))

end Orient.Evo.Dyn
