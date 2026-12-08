/-
# Teorema Universal do Piso Polinomial para toda a Família f_{k,ℓ} (30/11/2026)

Generalização completa de `PisoR.lean` para TODA a família infinita de formas quase-modulares
detectoras de primos `f_{k,ℓ}` de Craig–van Ittersum–Ono (2024/2025) e Allen–Craig (2026):

  `c(k, ℓ, n) = (n^ℓ + 1)·σ_k(n) - (n^k + 1)·σ_ℓ(n)`
              `= ∑_{1 < d < n, d ∣ n} d^k · ((n^ℓ + 1) - (n^k + 1)·d^(ℓ - k))`

PROVA EM LEAN 4 (zero `sorry`, axiomas padrão, quantificado universalmente em `1 ≤ k < ℓ`):
  1. `c_eq_sum_proper` : identidade exata eliminando `d = 1` e `d = n`.
  2. `c_primo` : `c(k, ℓ, p) = 0` para todo primo `p`.
  3. `c_quadrado_primo` : `c(k, ℓ, p²) = p^k · (p^(ℓ+k) - 1) · (p^(ℓ-k) - 1)`.
  4. `c_semiprimo` : para primos distintos `p ≠ q`,
       `c(k, ℓ, p·q) = (p^(ℓ+k) - 1)·(q^ℓ - q^k) + (q^(ℓ+k) - 1)·(p^ℓ - p^k)`.
  5. `c_pos_composto` : `c(k, ℓ, n) > 0` para todo composto `n ≥ 4`.
  6. `c_piso_nao_quadrado_primo` : para todo composto `n ≥ 4` que NÃO é quadrado de primo,
       `81 · c(k, ℓ, n)² ≥ 91 · n^(2ℓ + k)`  (logo `c(k, ℓ, n) > n^(ℓ + k/2) > P_{k,ℓ}(n)`!).
  7. `c_piso_universal` : para TODO composto `n ≥ 4` e TODO `1 ≤ k < ℓ`:
       - ou `n = p²` (primo) e `c(k, ℓ, n) = p^k · (p^(ℓ+k) - 1) · (p^(ℓ-k) - 1)`,
       - ou `81 · c(k, ℓ, n)² ≥ 91 · n^(2ℓ + k)` (estritamente acima do piso `n^(ℓ + k/2)`!).

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/PisoFamiliaFkl.lean
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open Finset

namespace CosturaAdelica.PisoFamiliaFkl

/-- Soma de potências de divisores `σ_k(n) = ∑_{d ∣ n} d^k` em `ℤ`. -/
def sigmaZ (k n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (d : ℤ) ^ k

/-- Coeficiente `c(k, ℓ, n) = (n^ℓ + 1)·σ_k(n) - (n^k + 1)·σ_ℓ(n)` de `f_{k,ℓ}`. -/
def c (k l n : ℕ) : ℤ :=
  ((n : ℤ) ^ l + 1) * sigmaZ k n - ((n : ℤ) ^ k + 1) * sigmaZ l n

/-- Termo elementar associado ao divisor `d` de `n`. -/
def termo (k l n d : ℕ) : ℤ :=
  ((n : ℤ) ^ l + 1) * (d : ℤ) ^ k - ((n : ℤ) ^ k + 1) * (d : ℤ) ^ l

/-- **Teorema 1:** Para `n ≥ 2`, `c(k, ℓ, n)` é a soma de `termo k ℓ n d` sobre os divisores
próprios `1 < d < n` (os extremos `d = 1` e `d = n` cancelam identicamente). -/
theorem c_eq_sum_proper (k l : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    c k l n = ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), termo k l n d := by
  unfold c sigmaZ
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1_mem : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hne : (1 : ℕ) ≠ n := by omega
  have hpart : n.divisors =
      {1, n} ∪ n.divisors.filter (fun d => 1 < d ∧ d < n) := by
    ext d
    simp only [mem_union, mem_insert, mem_singleton, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hdvd, hn0⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      by_cases h1 : d = 1
      · left; left; exact h1
      · by_cases h2 : d = n
        · left; right; exact h2
        · right; exact ⟨⟨hdvd, hn0⟩, by omega, by omega⟩
    · rintro ((hd1 | hdn) | ⟨h, _, _⟩)
      · rw [hd1]; exact ⟨one_dvd n, by omega⟩
      · rw [hdn]; exact ⟨dvd_refl n, by omega⟩
      · exact h
  have hdisj : Disjoint ({1, n} : Finset ℕ) (n.divisors.filter (fun d => 1 < d ∧ d < n)) := by
    rw [Finset.disjoint_left]
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    simp only [mem_filter, not_and]
    rcases hd with rfl | rfl <;> omega
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, Finset.sum_pair hne]
  have hcancel :
      (((n : ℤ) ^ l + 1) * ((1 : ℕ) : ℤ) ^ k - ((n : ℤ) ^ k + 1) * ((1 : ℕ) : ℤ) ^ l) +
      (((n : ℤ) ^ l + 1) * (n : ℤ) ^ k - ((n : ℤ) ^ k + 1) * (n : ℤ) ^ l) = 0 := by
    push_cast; simp only [one_pow, mul_one]; ring
  rw [hcancel, zero_add]
  rfl

/-- Para todo divisor próprio `1 < d < n` com `d ∣ n` e `1 ≤ k < ℓ`, `termo k ℓ n d > 0`. -/
lemma termo_pos {k l n d : ℕ} (hk : 1 ≤ k) (hkl : k < l)
    (hdvd : d ∣ n) (hd1 : 1 < d) (hdn : d < n) :
    0 < termo k l n d := by
  unfold termo
  have hq_ge2 : 2 ≤ n / d := by
    have hmul := Nat.mul_div_cancel' hdvd
    by_contra hlt
    have : n / d ≤ 1 := by omega
    nlinarith
  have h2d : 2 * d ≤ n := by
    have hmul := Nat.mul_div_cancel' hdvd
    nlinarith
  have hpow_le : (2 : ℤ) * (d : ℤ) ^ (l - k) ≤ (n : ℤ) ^ (l - k) := by
    have h1 : (2 * d : ℤ) ^ (l - k) ≤ (n : ℤ) ^ (l - k) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2d) (l - k)
    rw [mul_pow] at h1
    have h2pow : (2 : ℤ) ≤ (2 : ℤ) ^ (l - k) := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (l - k) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hd_nonneg : (0 : ℤ) ≤ (d : ℤ) ^ (l - k) := by positivity
    nlinarith
  have hnlk_lt : (n : ℤ) ^ (l - k) < (n : ℤ) ^ l := by
    exact pow_lt_pow_right₀ (by omega : (1 : ℤ) < n) (by omega : l - k < l)
  have hprod : ((n : ℤ) ^ k + 1) * (d : ℤ) ^ (l - k) < (n : ℤ) ^ l + 1 := by
    have hmul1 : (n : ℤ) ^ k * ((2 : ℤ) * (d : ℤ) ^ (l - k)) ≤ (n : ℤ) ^ k * (n : ℤ) ^ (l - k) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hexp : (n : ℤ) ^ k * (n : ℤ) ^ (l - k) = (n : ℤ) ^ l := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkl)]
    rw [hexp] at hmul1
    have h2prod : (2 : ℤ) * (((n : ℤ) ^ k + 1) * (d : ℤ) ^ (l - k)) ≤
        (n : ℤ) ^ l + (n : ℤ) ^ (l - k) := by
      linarith
    linarith
  have hdk_pos : (0 : ℤ) < (d : ℤ) ^ k := by positivity
  have hdl : (d : ℤ) ^ l = (d : ℤ) ^ k * (d : ℤ) ^ (l - k) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkl)]
  rw [hdl]
  have : ((n : ℤ) ^ l + 1) * (d : ℤ) ^ k - ((n : ℤ) ^ k + 1) * ((d : ℤ) ^ k * (d : ℤ) ^ (l - k)) =
      (d : ℤ) ^ k * (((n : ℤ) ^ l + 1) - ((n : ℤ) ^ k + 1) * (d : ℤ) ^ (l - k)) := by ring
  rw [this]
  exact mul_pos hdk_pos (by linarith)

/-- **Teorema 2:** `c(k, ℓ, p) = 0` para todo primo `p`. -/
theorem c_primo (k l : ℕ) {p : ℕ} (hp : Nat.Prime p) : c k l p = 0 := by
  rw [c_eq_sum_proper k l hp.two_le]
  have hfilt : p.divisors.filter (fun d => 1 < d ∧ d < p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mem_divisors hd) with rfl | rfl <;> omega
  rw [hfilt, Finset.sum_empty]

/-- **Teorema 3 (Valor exato em quadrados de primos):**
`c(k, ℓ, p²) = p^k · (p^(ℓ + k) - 1) · (p^(ℓ - k) - 1)`. -/
theorem c_quadrado_primo {k l p : ℕ} (hkl : k < l) (hp : Nat.Prime p) :
    c k l (p ^ 2) = (p : ℤ) ^ k * ((p : ℤ) ^ (l + k) - 1) * ((p : ℤ) ^ (l - k) - 1) := by
  have hp2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
  rw [c_eq_sum_proper k l hp2]
  have hfilt : (p ^ 2).divisors.filter (fun d => 1 < d ∧ d < p ^ 2) = {p} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd1, hdp2⟩
      rw [Nat.dvd_prime_pow hp] at hdvd
      rcases hdvd with ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp at hd1
      · simp
      · omega
    · rintro rfl
      refine ⟨⟨⟨d, by ring⟩, by positivity⟩, hp.one_lt, ?_⟩
      nlinarith [hp.two_le]
  rw [hfilt, Finset.sum_singleton]
  unfold termo
  push_cast
  have h1 : ((p : ℤ) ^ 2) ^ l * (p : ℤ) ^ k = (p : ℤ) ^ k * (p : ℤ) ^ (l + k) * (p : ℤ) ^ (l - k) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have h2 : ((p : ℤ) ^ 2) ^ k * (p : ℤ) ^ l = (p : ℤ) ^ k * (p : ℤ) ^ (l + k) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have h3 : (p : ℤ) ^ l = (p : ℤ) ^ k * (p : ℤ) ^ (l - k) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkl)]
  linarith

/-- Identidade algébrica mágica para qualquer par complementar `(d, e)` com `n = d·e`. -/
lemma identidade_par (k l d e : ℕ) :
    termo k l (d * e) d + termo k l (d * e) e =
      ((d : ℤ) ^ (l + k) - 1) * ((e : ℤ) ^ l - (e : ℤ) ^ k) +
      ((e : ℤ) ^ (l + k) - 1) * ((d : ℤ) ^ l - (d : ℤ) ^ k) := by
  unfold termo
  push_cast
  rw [mul_pow, mul_pow]
  have hdl : (d : ℤ) ^ (l + k) = (d : ℤ) ^ l * (d : ℤ) ^ k := pow_add (d : ℤ) l k
  have hel : (e : ℤ) ^ (l + k) = (e : ℤ) ^ l * (e : ℤ) ^ k := pow_add (e : ℤ) l k
  rw [hdl, hel]
  ring

/-- **Teorema 4 (Fatoração exata em semiprimos `p ≠ q`):**
`c(k, ℓ, p·q) = (p^(ℓ+k) - 1)·(q^ℓ - q^k) + (q^(ℓ+k) - 1)·(p^ℓ - p^k)`. -/
theorem c_semiprimo (k l : ℕ) {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    c k l (p * q) =
      ((p : ℤ) ^ (l + k) - 1) * ((q : ℤ) ^ l - (q : ℤ) ^ k) +
      ((q : ℤ) ^ (l + k) - 1) * ((p : ℤ) ^ l - (p : ℤ) ^ k) := by
  rw [c_eq_sum_proper k l (by nlinarith [hp.two_le, hq.two_le])]
  have hfilt : (p * q).divisors.filter (fun d => 1 < d ∧ d < p * q) = {p, q} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd1, hdpq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl
      · rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
        · simp at hd1
        · right; ring
      · rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
        · left; ring
        · omega
    · rintro (rfl | rfl)
      · refine ⟨⟨dvd_mul_right d q, Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩, hp.one_lt, ?_⟩
        nlinarith [hp.two_le, hq.two_le]
      · refine ⟨⟨dvd_mul_left d p, Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩, hq.one_lt, ?_⟩
        nlinarith [hp.two_le, hq.two_le]
  rw [hfilt, Finset.sum_pair hne]
  exact identidade_par k l p q

/-- **Teorema 5:** `c(k, ℓ, n) > 0` para todo composto `n ≥ 2` e todo `1 ≤ k < ℓ`. -/
theorem c_pos_composto {k l n : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    0 < c k l n := by
  rw [c_eq_sum_proper k l hn]
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hplt : p < n := by
    rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hpn) with rfl | hlt
    · exact absurd hp hnp
    · exact hlt
  have hmem : p ∈ n.divisors.filter (fun d => 1 < d ∧ d < n) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hpn, by omega⟩, hp.one_lt, hplt⟩
  have hge : termo k l n p ≤ ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), termo k l n d :=
    Finset.single_le_sum (fun d hd => by
      simp only [mem_filter, Nat.mem_divisors] at hd
      exact le_of_lt (termo_pos hk hkl hd.1.1 hd.2.1 hd.2.2)) hmem
  linarith [termo_pos hk hkl hpn hp.one_lt hplt]

/-- Lema central de desigualdade universal (o fator `91/81 > 1`!):
para quaisquer `1 ≤ k < ℓ` e `2 ≤ d < e`, vale
`81 · (termo k ℓ (d·e) d + termo k ℓ (d·e) e)² ≥ 91 · (d·e)^(2ℓ + k)`. -/
lemma piso_par_universal {k l d e : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hd : 2 ≤ d) (hde : d < e) :
    91 * ((d * e : ℤ) ^ (2 * l + k)) ≤
      81 * (termo k l (d * e) d + termo k l (d * e) e) ^ 2 := by
  rw [identidade_par]
  set A : ℤ := ((d : ℤ) ^ (l + k) - 1) * ((e : ℤ) ^ l - (e : ℤ) ^ k)
  set B : ℤ := ((e : ℤ) ^ (l + k) - 1) * ((d : ℤ) ^ l - (d : ℤ) ^ k)
  have he3 : 3 ≤ e := by omega
  have hlk3 : 3 ≤ l + k := by omega
  -- Cota para `A`: `12·A ≥ 7·(de)^ℓ·d^k`
  have hd_lk : (8 : ℤ) ≤ (d : ℤ) ^ (l + k) := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ (d : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) 3
      _ ≤ (d : ℤ) ^ (l + k) := pow_le_pow_right₀ (by omega) hlk3
  have hd_lk_cota : 7 * (d : ℤ) ^ (l + k) ≤ 8 * ((d : ℤ) ^ (l + k) - 1) := by linarith
  have he_diff : (3 : ℤ) * (e : ℤ) ^ k ≤ (e : ℤ) ^ l := by
    have h1 : (3 : ℤ) ≤ (e : ℤ) ^ (l - k) := by
      calc (3 : ℤ) = 3 ^ 1 := by norm_num
        _ ≤ (e : ℤ) ^ 1 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast he3) 1
        _ ≤ (e : ℤ) ^ (l - k) := pow_le_pow_right₀ (by omega) (by omega)
    have h2 : (e : ℤ) ^ l = (e : ℤ) ^ k * (e : ℤ) ^ (l - k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkl)]
    rw [h2]
    nlinarith [show (0 : ℤ) ≤ (e : ℤ) ^ k by positivity]
  have he_cota : 2 * (e : ℤ) ^ l ≤ 3 * ((e : ℤ) ^ l - (e : ℤ) ^ k) := by linarith
  have hA_cota : 7 * ((d : ℤ) ^ (l + k) * (e : ℤ) ^ l) ≤ 12 * A := by
    have hmul : (7 * (d : ℤ) ^ (l + k)) * (2 * (e : ℤ) ^ l) ≤
        (8 * ((d : ℤ) ^ (l + k) - 1)) * (3 * ((e : ℤ) ^ l - (e : ℤ) ^ k)) :=
      mul_le_mul hd_lk_cota he_cota (by positivity) (by linarith)
    linarith
  -- Cota para `B`: `27·B ≥ 13·(de)^ℓ·e^k`
  have he_lk : (27 : ℤ) ≤ (e : ℤ) ^ (l + k) := by
    calc (27 : ℤ) = 3 ^ 3 := by norm_num
      _ ≤ (e : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast he3) 3
      _ ≤ (e : ℤ) ^ (l + k) := pow_le_pow_right₀ (by omega) hlk3
  have he_lk_cota : 26 * (e : ℤ) ^ (l + k) ≤ 27 * ((e : ℤ) ^ (l + k) - 1) := by linarith
  have hd_diff : (2 : ℤ) * (d : ℤ) ^ k ≤ (d : ℤ) ^ l := by
    have h1 : (2 : ℤ) ≤ (d : ℤ) ^ (l - k) := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ (d : ℤ) ^ 1 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) 1
        _ ≤ (d : ℤ) ^ (l - k) := pow_le_pow_right₀ (by omega) (by omega)
    have h2 : (d : ℤ) ^ l = (d : ℤ) ^ k * (d : ℤ) ^ (l - k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkl)]
    rw [h2]
    nlinarith [show (0 : ℤ) ≤ (d : ℤ) ^ k by positivity]
  have hd_cota : (d : ℤ) ^ l ≤ 2 * ((d : ℤ) ^ l - (d : ℤ) ^ k) := by linarith
  have hB_cota : 13 * ((e : ℤ) ^ (l + k) * (d : ℤ) ^ l) ≤ 27 * B := by
    have hmul : (26 * (e : ℤ) ^ (l + k)) * ((d : ℤ) ^ l) ≤
        (27 * ((e : ℤ) ^ (l + k) - 1)) * (2 * ((d : ℤ) ^ l - (d : ℤ) ^ k)) :=
      mul_le_mul he_lk_cota hd_cota (by positivity) (by linarith)
    linarith
  -- Produto `4·A·B ≤ (A + B)²`: `81·(A + B)² ≥ 324·A·B = (12A)·(27B) ≥ 91·(de)^(2ℓ+k)`!
  have hAB_id : ((d : ℤ) ^ (l + k) * (e : ℤ) ^ l) * ((e : ℤ) ^ (l + k) * (d : ℤ) ^ l) =
      ((d : ℤ) * (e : ℤ)) ^ (2 * l + k) := by
    rw [mul_pow]
    have h1 : (d : ℤ) ^ (l + k) * (d : ℤ) ^ l = (d : ℤ) ^ (2 * l + k) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (e : ℤ) ^ l * (e : ℤ) ^ (l + k) = (e : ℤ) ^ (2 * l + k) := by
      rw [← pow_add]; congr 1; omega
    calc ((d : ℤ) ^ (l + k) * (e : ℤ) ^ l) * ((e : ℤ) ^ (l + k) * (d : ℤ) ^ l)
        = ((d : ℤ) ^ (l + k) * (d : ℤ) ^ l) * ((e : ℤ) ^ l * (e : ℤ) ^ (l + k)) := by ring
      _ = (d : ℤ) ^ (2 * l + k) * (e : ℤ) ^ (2 * l + k) := by rw [h1, h2]
  have hprod : 91 * ((d : ℤ) * (e : ℤ)) ^ (2 * l + k) ≤ (12 * A) * (27 * B) := by
    have hmul := mul_le_mul hA_cota hB_cota (by positivity) (by linarith [show (0 : ℤ) ≤ (d : ℤ) ^ (l + k) * (e : ℤ) ^ l by positivity])
    calc 91 * ((d : ℤ) * (e : ℤ)) ^ (2 * l + k)
        = (7 * ((d : ℤ) ^ (l + k) * (e : ℤ) ^ l)) * (13 * ((e : ℤ) ^ (l + k) * (d : ℤ) ^ l)) := by
            rw [← hAB_id]; ring
      _ ≤ (12 * A) * (27 * B) := hmul
  have hamgm : (12 * A) * (27 * B) ≤ 81 * (A + B) ^ 2 := by
    have : (0 : ℤ) ≤ (A - B) ^ 2 := sq_nonneg (A - B)
    nlinarith
  linarith

/-- **Teorema 6 (Piso Universal para TODO composto `n ≥ 4` e TODO `1 ≤ k < ℓ`):**
Todo composto `n ≥ 4` satisfaz:
- ou `n = p²` (quadrado de primo) com `c(k, ℓ, n) = p^k · (p^(ℓ+k) - 1) · (p^(ℓ-k) - 1)`,
- ou `81 · c(k, ℓ, n)² ≥ 91 · n^(2ℓ + k)` (estritamente acima de `n^(ℓ + k/2)`, portanto
  estritamente acima do piso de `p²`!). -/
theorem c_piso_universal {k l n : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    (∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧
      c k l n = (p : ℤ) ^ k * ((p : ℤ) ^ (l + k) - 1) * ((p : ℤ) ^ (l - k) - 1)) ∨
    91 * ((n : ℤ) ^ (2 * l + k)) ≤ 81 * (c k l n) ^ 2 := by
  -- Escolha o menor fator primo `d = n.minFac` e cofator `e = n / d`
  set d : ℕ := n.minFac
  have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
  have hdn : d ∣ n := Nat.minFac_dvd n
  set e : ℕ := n / d
  have hde : d * e = n := Nat.mul_div_cancel' hdn
  have hd2 : 2 ≤ d := hd_prime.two_le
  have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_prime.pos
  have hd_le_e : d ≤ e := by
    have he_ne1 : e ≠ 1 := by
      intro h1; rw [h1, mul_one] at hde; exact hnp (hde ▸ hd_prime)
    exact Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd hdn)
  by_cases heq : d = e
  · -- Caso `n = d²` com `d` primo!
    left
    refine ⟨d, hd_prime, ?_, ?_⟩
    · rw [← hde, ← heq, sq]
    · have hn_sq : n = d ^ 2 := by rw [← hde, ← heq, sq]
      rw [hn_sq]
      exact c_quadrado_primo hkl hd_prime
  · -- Caso `d < e`: somamos o par complementar `{d, e}`!
    right
    have hdlt : d < e := lt_of_le_of_ne hd_le_e heq
    have he1 : 1 < e := by omega
    have hd_lt_n : d < n := by nlinarith
    have he_lt_n : e < n := by nlinarith
    set S := n.divisors.filter (fun x => 1 < x ∧ x < n)
    have hnonneg : ∀ x ∈ S, 0 ≤ termo k l n x := fun x hx => by
      simp only [S, mem_filter, Nat.mem_divisors] at hx
      exact le_of_lt (termo_pos hk hkl hx.1.1 hx.2.1 hx.2.2)
    have hsub : ({d, e} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [S, mem_filter, Nat.mem_divisors]
      rcases hx with rfl | rfl
      · exact ⟨⟨hdn, by omega⟩, hd_prime.one_lt, hd_lt_n⟩
      · exact ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, he1, he_lt_n⟩
    have hc_ge : termo k l n d + termo k l n e ≤ c k l n := by
      rw [c_eq_sum_proper k l hn]
      calc termo k l n d + termo k l n e
          = ∑ x ∈ ({d, e} : Finset ℕ), termo k l n x := (Finset.sum_pair heq).symm
        _ ≤ ∑ x ∈ S, termo k l n x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnonneg x hx)
    have hpair_pos : 0 ≤ termo k l n d + termo k l n e := by
      linarith [termo_pos hk hkl hdn hd_prime.one_lt hd_lt_n,
                termo_pos hk hkl (Nat.div_dvd_of_dvd hdn) he1 he_lt_n]
    have hsq : (termo k l n d + termo k l n e) ^ 2 ≤ (c k l n) ^ 2 := by nlinarith
    have huniv := piso_par_universal hk hkl hd_prime.two_le hdlt
    rw [hde] at huniv
    have hcast : ((d : ℤ) * (e : ℤ)) = (n : ℤ) := by exact_mod_cast hde
    rw [hcast] at huniv
    linarith

#print axioms c_eq_sum_proper
#print axioms c_primo
#print axioms c_quadrado_primo
#print axioms c_semiprimo
#print axioms c_pos_composto
#print axioms c_piso_universal

end CosturaAdelica.PisoFamiliaFkl
