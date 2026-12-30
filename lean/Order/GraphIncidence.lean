import Order.GraphMoments
import Orient.Vib.Mod.Support

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def nearRoots (i : Fin b.free) (j : ℕ) :=
  univ.filter fun h : Fin b.free => ∃ v ∈ Concrete.box (4*2^j),
    (move G.frame v (G.root h)).1 = G.ext.map i

def incident (i : Fin b.free) (k : ℕ) : Finset (TestIndex b k) :=
  univ.filter fun w => w.1 ∈ G.nearRoots i w.2.1.val

lemma root_count (i : Fin b.free) (j : ℕ) :
    ((G.nearRoots i j).card:ℝ) ≤ 6*81*((2:ℝ)^j)^2 := by
  have reach (h) (hh : h ∈ G.nearRoots i j) :
      ∃ v ∈ Concrete.box (4*2^j), (move G.frame v (G.root h)).1 = G.ext.map i := by
    simpa only [nearRoots,mem_filter,mem_univ,true_and] using hh
  choose! v mem hit using reach
  let code (h : Fin b.free) := (v h,(move G.frame (v h) (G.root h)).2)
  have inj : Set.InjOn code ↑(G.nearRoots i j) := by
    intro h hh k hk eq
    obtain ⟨same,dir⟩ := Prod.mk.inj eq
    have arrival : move G.frame (v h) (G.root h) = move G.frame (v k) (G.root k) :=
      Prod.ext ((hit h hh).trans (hit k hk).symm) dir
    rw [same] at arrival
    exact G.ext.map.injective (congrArg Prod.fst ((move G.frame (v k)).injective arrival))
  have count : (G.nearRoots i j).card ≤ (Concrete.box (4*2^j) ×ˢ (univ : Finset (Fin 6))).card :=
    card_le_card_of_injOn code (fun h hh => mem_product.mpr ⟨mem h hh,mem_univ _⟩) inj
  have square (n : ℕ) : (Concrete.box n).card = (2*n+1)^2 := by
    rw [Concrete.box,card_product,Int.card_Icc,
      show (↑n+1-(-(n:ℤ))).toNat = 2*n+1 by omega,pow_two]
  refine (Nat.cast_le.mpr count).trans ?_
  rw [card_product,card_univ,Fintype.card_fin,square]
  push_cast
  rw [mul_comm _ (6:ℝ),mul_assoc (6:ℝ),show (81:ℝ) = 9^2 by norm_num,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]) _

lemma incidence (i : Fin b.free) (k : ℕ) :
    ∑ w ∈ G.incident i k, (1/16:ℝ)^w.2.1.val ≤ 6*24300 := by
  have levels : ∑ w ∈ G.incident i k, (1/16:ℝ)^w.2.1.val =
      ∑ j ∈ range (k+1), (G.nearRoots i j).card * ((Fintype.card (Mod.Test j):ℝ)*(1/16:ℝ)^j) := by
    rw [incident,sum_filter,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sigma]
    rw [sum_comm,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp only [sum_const,nsmul_eq_mul,card_univ]
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_left_comm]
  rw [levels]
  refine le_trans (b := ∑ j ∈ range (k+1), (6*81*60)*(1/4:ℝ)^j) (sum_le_sum fun j _ => ?_) ?_
  · have tests : (Fintype.card (Mod.Test j):ℝ) ≤ 60 := by exact_mod_cast Mod.test_count j
    refine (mul_le_mul (G.root_count i j) (mul_le_mul_of_nonneg_right tests (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_right_comm (2:ℝ) j 2,show (1/4:ℝ) = 2^2*(1/16) by norm_num,mul_pow]
    ring
  rw [← mul_sum]
  linarith only [Cpl.geometric (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (k+1)]

end Orient.Vib.Pinned.Net
