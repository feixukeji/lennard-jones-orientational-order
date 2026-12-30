import Order.Winding
import Order.Alphabet

/-! The two exceptional translations use a linear number of bits in the
depth of the first tree. This estimate counts the literal `labelSet`
appearing in the encoder. -/
noncomputable section
open LJ Set Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {B : Book} {j n : ℕ} {p : Period} {X : Cloud} {γ : ℝ}

lemma tree_height (hx : r.admissible j p X) (γ : ℝ) :
    gridLevel r j + 1 ≤ (encode r γ j p X).occupied p (r.a.M j) := by
  let K := fixed r j p X
  have t (i : ℕ) : 1 ≤ (K.image (Record.cellIndex p (2^i))).card :=
    Finset.card_pos.mpr ((fixed_nonempty hx).image _)
  have u := Finset.sum_le_sum (s := Finset.range (gridLevel r j+1)) (fun i _ => t i)
  rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_range] at u
  exact u

lemma affordable.size (h : affordable r B γ j p n X) (g : 0 < γ) (u : γ < 1) :
    1 ≤ n ∧ r.a.M j ≤ 2^n ∧ (vertices r j p X).card ≤ 527^2*n := by
  have nz : 0 ≤ W r j p X :=
    le_trans (by positivity) ((encode r 1 j p X).W_lower (failed p (r.spacing j) (r.a.tol j) X))
  have t : (encode r 1 j p X).occupied p (r.a.M j) ≤ n := by
    exact_mod_cast (show ((encode r 1 j p X).occupied p (r.a.M j):ℝ) ≤ n by
      linarith only [h.base g u,nz])
  have v := (tree_height h.1 1).trans t
  have c := (Finset.card_le_card (leaves_sub h.1)).trans (envelope_bound _ _ _ _ 1)
  exact ⟨by omega,(Nat.le_pow_clog (by decide : 1 < 2) (r.a.M j)).trans
    (Nat.pow_le_pow_right (by decide) (by change gridLevel r j ≤ n; omega)),
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (c.trans (Nat.mul_le_mul_left _ t))⟩

def moveSet (n : ℕ) : Finset Move :=
  Finset.univ ×ˢ Concrete.box (2^(28*n))

lemma moveSet_card (hn : 1 ≤ n) : (moveSet n).card ≤ 2^(64*n) := by
  have aux (a : ℕ) : (Finset.Icc (-(a:ℤ)) a).card = 2*a+1 := by
    rw [Int.card_Icc]; omega
  let t := 2^(28*n)
  have ht : 0 < t := by unfold t; positivity
  rw [moveSet,Finset.card_product,Finset.card_univ,Fintype.card_fin,Concrete.box,
    Finset.card_product,aux]
  calc
    6 * ((2*t+1)*(2*t+1)) ≤ 6*((3*t)*(3*t)) := by gcongr <;> omega
    _ ≤ 2^6 * (t*t) := by nlinarith
    _ = 2^(6+28*n+28*n) := by rw [pow_add,pow_add,mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma moves_radius (h : affordable r B γ j p n X) (g : 0 < γ) (u : γ < 1) :
    100*((vertices r j p X).card+1)*r.a.M j ≤ 2^(28*n) := by
  obtain ⟨hn,hm,hv⟩ := h.size g u
  have a : n < 2^n := Nat.lt_two_pow_self
  calc
    _ ≤ 2^25 * 2^n * 2^n := Nat.mul_le_mul (by norm_num; omega) hm
    _ = 2^(25+n+n) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma bond_in (R : Ready r j) (h : affordable r B γ j p n X) (g : 0 < γ) (u : γ < 1)
    (pr : Predictions r j p X) (hs : prec r.a ≤ 1/1000) (e) :
    bondMove r j p X e ∈ moveSet n := by
  obtain ⟨z,a,b⟩ := bond_meets R p X e
  have t := move_size R h.1 pr hs a b
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
  have l := moves_radius h g u
  change (bondMove r j p X e).2 ∈ Concrete.box _ at t
  simp only [Concrete.box,Finset.mem_product,Finset.mem_Icc] at t ⊢
  omega

lemma count_labels (R : Ready r j) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (g : 0 < γ) (u : γ < 1) (A : Finset Cloud)
    (adm : ∀ X ∈ A, affordable r B γ j p n X)
    (good : ∀ X ∈ A, AtlasOK r j p X ∧ Predictions r j p X)
    (same : ∀ X ∈ A, ∀ Y ∈ A, layout r j p X = layout r j p Y) :
    (A.image (labelSet r j p)).card ≤ 2^(128*n) := by
  rcases A.eq_empty_or_nonempty with h|⟨Z,hZ⟩
  · simp [h]
  obtain ⟨s,c,t⟩ := two_transitions R hp hs p Z
  let I := A.image (labelSet r j p)
  choose f hf using fun i : I => Finset.mem_image.mp i.property
  let code (i : I) (e : s) : moveSet n :=
    ⟨bondMove r j p (f i) e.val,bond_in R (adm _ (hf i).1) g u (good _ (hf i).1).2 hs e.val⟩
  have inj : Function.Injective code := by
    intro i k eq
    obtain ⟨a,b⟩ := hf i
    obtain ⟨d,e⟩ := hf k
    obtain ⟨oi,pi⟩ := good _ a
    obtain ⟨ok,pk⟩ := good _ d
    have pair : Paired r j p (f i) (f k) :=
      ⟨(adm _ a).1,(adm _ d).1,pi,pk,same _ a _ d⟩
    refine Subtype.ext (b.symm.trans ((t _ _ pair (same _ a Z hZ) oi ok ?_).trans e))
    intro v hv
    exact congrArg Subtype.val (congrFun eq ⟨v,hv⟩)
  have l := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at l
  have q := moveSet_card ((adm _ hZ).size g u).1
  refine l.trans ((Nat.pow_le_pow_left q s.card).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left (64*n) c).trans_eq (by ring))

end Orient.Rec.Fibre
