import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4.H2
-- Credit: @Anuraag-Tripathi

/-! Small seed factors exclude three exact two-adic valuations of the exponent
on two. At valuation four the seed forces a repeated prime 65537 of even
multiplicity. In either remaining branch, the fixed-prime-count finiteness
theorem turns a bound on the exponent of two into a bound on the odd part. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R1

open scoped BigOperators

private theorem seed_component {a d : ℕ} (h : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 1 + 2 ^ a := by
  have he : a = d * (2 * (a / (2 * d)) + 1) := calc
    a = d + (2 * d) * (a / (2 * d)) := by
      simpa only [h] using (Nat.mod_add_div a (2 * d)).symm
    _ = _ := by ring
  have ho : Odd (2 * (a / (2 * d)) + 1) := ⟨_, rfl⟩
  calc
    2 ^ d + 1 ∣ (2 ^ d) ^ (2 * (a / (2 * d)) + 1) + 1 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2 ^ d) 1
    _ = 1 + 2 ^ a := by rw [← pow_mul, ← he, Nat.add_comm]

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → Even (n.factorization 65537) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ≤ padicValNat 2 n → 64 ∣ padicValNat 2 n → padicValNat 2 n ≤ A


set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  let A := max 63 (max A₁ A₂)
  let T := ⋃ k ∈ Set.Iic (A + 2), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hT : T.Finite := (Set.finite_Iic (A + 2)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨M, hM⟩ := (hT.image (fun n => n / 2 ^ padicValNat 2 n)).bddAbove
  refine ⟨M, fun n hn hns S hS hg hw h4 h3 hN => ?_⟩
  let a := padicValNat 2 n
  change 4 ∣ a at h4
  have hmin (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := by
    have sub : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
    have hsing := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.admissible_of_subset sub hg hw).2
    simp only [Finset.card_singleton, Nat.cast_one, Finset.prod_singleton] at hsing
    have hz128 : (128 : ℚ) ≤ z := by exact_mod_cast (hg z hz).1
    rw [div_le_iff₀ (by linarith : (0 : ℚ) < z - 2 - 1)] at hsing
    have hq : (2100 : ℚ) ≤ z := by linarith
    exact_mod_cast hq
  have newGood : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨hmin z hz, (hg z hz).2⟩
  have small {p : ℕ} (h : p < 2100) : p ∉ S := fun hp => h.not_ge (hmin p hp)
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have component {p : ℕ} (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← balance]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have pair {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (ne : p ≠ q) :
      (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
    have sub : ({p, q} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) sub
    rwa [Finset.prod_pair ne, balance] at hd
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (out : p ∉ S) (hd : p ∣ n) :
      n.factorization p = 1 := by
    have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
    by_contra ne
    have sq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization p)
    exact out ((hS p).mpr ⟨hp, hp2, sq⟩)
  have oddDvd {p : ℕ} (hp : Odd p) (hd : p ∣ 2 * n) : p ∣ n :=
    (Nat.coprime_two_right.mpr hp).dvd_of_dvd_mul_left hd
  have no9 : ¬ 9 ∣ n := fun hd =>
    small (by decide : 3 < 2100) ((hS 3).mpr
      ⟨Nat.prime_three, by decide, by simpa only [show (3 : ℕ)^2 = 9 by decide] using hd⟩)
  have seed {p d : ℕ} (hpo : Odd p) (hd : 0 < d) (hf : p ∣ 2 ^ d + 1)
      (ha : a % (2 * d) = d) : p ∣ n := by
    have hapos : 0 < a := by
      by_contra! h
      have ha0 : a = 0 := by omega
      simp [ha0] at ha
      omega
    have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    have h2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
    have hcomp : 1 + 2 ^ a ∣ 2 * n := hfac ▸ component (mem Nat.prime_two h2)
    exact oddDvd hpo (hf.trans ((seed_component ha).trans hcomp))
  have shift {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (out : p ∉ S) (hd : p ∣ n) :
      1 + p ∣ 2 * n := by
    have h := component (mem hp hd)
    rwa [simple hp hp2 out hd, pow_one] at h
  have no4 : a % 8 ≠ 4 := by
    intro ha
    have h17 : 17 ∣ n := seed (d := 4) (by decide) (by decide) (by decide) ha
    exact no9 (oddDvd (by decide) ((by decide : 9 ∣ 1 + 17).trans
      (shift (by decide) (by decide) (small (by decide)) h17)))
  have no8 : a % 16 ≠ 8 := by
    intro ha
    have h257 : 257 ∣ n := seed (d := 8) (by decide) (by decide) (by decide) ha
    have prime257 : Nat.Prime 257 := by norm_num
    have h43 : 43 ∣ n := oddDvd (by decide) ((by decide : 43 ∣ 1 + 257).trans
      (shift prime257 (by decide) (small (by decide)) h257))
    have h11 : 11 ∣ n := oddDvd (by decide) ((by decide : 11 ∣ 1 + 43).trans
      (shift (by decide) (by decide) (small (by decide)) h43))
    have hv257 := simple prime257 (by decide) (small (by decide)) h257
    have hv11 := simple (by decide : Nat.Prime 11) (by decide) (small (by decide)) h11
    have hpair := pair (mem prime257 h257) (mem (by decide : Nat.Prime 11) h11) (by decide)
    simp only [hv257, hv11, pow_one] at hpair
    exact no9 (oddDvd (by decide) ((by decide : 9 ∣ (1 + 257) * (1 + 11)).trans hpair))
  have no32 : a % 64 ≠ 32 := by
    intro ha
    have h641 : 641 ∣ n := seed (d := 32) (by decide) (by decide) (by norm_num) ha
    have h107 : 107 ∣ n := oddDvd (by decide) ((by decide : 107 ∣ 1 + 641).trans
      (shift (by norm_num) (by decide) (small (by decide)) h641))
    exact no9 (oddDvd (by decide) ((by decide : 9 ∣ 1 + 107).trans
      (shift (by norm_num) (by decide) (small (by decide)) h107)))
  have h16 : a % 16 = 0 := by
    have h4m := Nat.dvd_iff_mod_eq_zero.mp h4
    omega
  have hbound : a ≤ A := by
    by_cases hs : a < 64
    · exact (show a ≤ 63 by omega).trans (le_max_left _ _)
    have cases : a % 32 = 16 ∨ 64 ∣ a := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    rcases cases with ha | ha
    · have hF : 65537 ∣ n := seed (d := 16) (by decide) (by decide) (by decide) ha
      have hFS : 65537 ∈ S := by
        by_contra out
        have hf := shift (by norm_num) (by decide) out hF
        exact no9 (oddDvd (by decide) ((by decide : 9 ∣ 1 + 65537).trans hf))
      have heven := (hN S (fun _ hz => hz) (fun z hz => ⟨((hS z).mp hz).1, hg z hz⟩) hw).2
        65537 hFS (by decide)
      exact (h₁ n hn hns S hS newGood hw h4 h3 hN ha hFS heven).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h₂ n hn hns S hS newGood hw h4 h3 hN (by omega) ha).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hc : n.primeFactors.card ≤ A + 2 :=
    (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn).trans (by omega)
  exact hM ⟨n, Set.mem_biUnion (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R1
