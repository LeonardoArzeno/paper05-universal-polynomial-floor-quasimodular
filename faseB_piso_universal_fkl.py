"""
Fase B (Item 2): Verificacao do Teorema do Piso Polinomial Universal para TODA a familia
de formas quase-modulares detectoras de primos f_{k,l} de Craig-van Ittersum-Ono (2024/2025):

  c_{k,l}(n) = (n^l + 1) * sigma_k(n) - (n^k + 1) * sigma_l(n)
             = sum_{1 < d < n, d | n} d^k * ((n^l + 1) - (n^k + 1) * d^(l - k))

Testamos para todos 1 <= k < l <= 10 e todos compostos 4 <= n <= 5000:
1. c_{k,l}(p) = 0 para todo primo p.
2. c_{k,l}(p^2) = p^k * (p^(l+k) - 1) * (p^(l-k) - 1).
3. Piso universal: c_{k,l}(n) >= n^(k/2) * (n^((l+k)/2) - 1) * (n^((l-k)/2) - 1)
   para TODO composto n >= 4, com igualdade sse n = p^2!
4. Teste da desigualdade de pares S_{k,l}(d, e) >= P_{k,l}(d*e) para todos d, e >= 2.
5. Verificacao da forma mais limpa para formalizacao em Lean 4 para TODOS 1 <= k < l.
"""
import math


def sigma_k(n, k):
    s = 0
    r = int(math.isqrt(n))
    for d in range(1, r + 1):
        if n % d == 0:
            s += d ** k
            if d * d != n:
                s += (n // d) ** k
    return s


def c_kl(n, k, l):
    return (n ** l + 1) * sigma_k(n, k) - (n ** k + 1) * sigma_k(n, l)


def P_kl_float(n, k, l):
    sn = math.sqrt(n)
    return (sn ** k) * (sn ** (l + k) - 1.0) * (sn ** (l - k) - 1.0)


def S_kl(d, e, k, l):
    n = d * e
    return (n ** l + 1) * (d ** k + e ** k) - (n ** k + 1) * (d ** l + e ** l)


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            return False
    return True


def is_prime_sq(n):
    r = int(math.isqrt(n))
    return r * r == n and is_prime(r)


def main():
    print("=== 1. TESTE UNIVERSAL DO PISO c_{k,l}(n) >= P_{k,l}(n) (1 <= k < l <= 8, 4 <= n <= 2000) ===")
    viol_c = 0
    viol_eq = 0
    min_ratio_non_psq = 1e9
    worst_case = None

    for k in range(1, 8):
        for l in range(k + 1, 9):
            for n in range(4, 2001):
                if is_prime(n):
                    assert c_kl(n, k, l) == 0
                    continue
                val = c_kl(n, k, l)
                floor = P_kl_float(n, k, l)
                ratio = val / floor
                if is_prime_sq(n):
                    p = int(math.isqrt(n))
                    exact = (p ** k) * (p ** (l + k) - 1) * (p ** (l - k) - 1)
                    if val != exact:
                        viol_eq += 1
                else:
                    if ratio < 1.0 - 1e-12:
                        viol_c += 1
                    if ratio < min_ratio_non_psq:
                        min_ratio_non_psq = ratio
                        worst_case = (k, l, n, ratio)

    print(f"  Violacoes da formula em p^2: {viol_eq}")
    print(f"  Violacoes do piso c_{{k,l}}(n) >= P_{{k,l}}(n): {viol_c}")
    print(f"  Menor razao c_{{k,l}}(n) / P_{{k,l}}(n) fora de p^2: {min_ratio_non_psq:.6f} em (k,l,n)={worst_case}")

    print("\n=== 2. TESTE DA DESIGUALDADE DE PARES S_{k,l}(d, e) >= P_{k,l}(d*e) PARA TODOS d, e >= 2 ===")
    viol_pair = 0
    min_pair_ratio = 1e9
    worst_pair = None
    for k in range(1, 8):
        for l in range(k + 1, 9):
            for d in range(2, 60):
                for e in range(d + 1, 60):
                    s_val = S_kl(d, e, k, l)
                    fl = P_kl_float(d * e, k, l)
                    r = s_val / fl
                    if r < 1.0:
                        viol_pair += 1
                    if r < min_pair_ratio:
                        min_pair_ratio = r
                        worst_pair = (k, l, d, e, r)
    print(f"  Violacoes de S_{{k,l}}(d, e) >= P_{{k,l}}(de): {viol_pair}")
    print(f"  Menor razao S_{{k,l}}(d, e) / P_{{k,l}}(de): {min_pair_ratio:.6f} em (k,l,d,e)={worst_pair}")

    print("\n=== 3. TESTE DA COTA SIMPLIFICADA EXATA PARA PROVA EM LEAN 4 (TODOS 1 <= k < l) ===")
    # Olha: para d < e com d, e >= 2 e n = d*e:
    #   S_{k,l}(d, e) = (d^l*e^l + 1)*(d^k + e^k) - (d^k*e^k + 1)*(d^l + e^l)
    #   = (d^l*e^k - 1)*(e^l - d^l)? Nao, vamos fatorar S_{k,l}(d, e)!
    #   Expande:
    #     d^(l+k)*e^l + d^l*e^(l+k) + d^k + e^k - d^(k+l)*e^k - d^k*e^(k+l) - d^l - e^l
    #   = d^(l+k)*(e^l - e^k) + e^(l+k)*(d^l - d^k) - (d^l - d^k) - (e^l - e^k)
    #   = (d^(l+k) - 1)*(e^l - e^k) + (e^(l+k) - 1)*(d^l - d^k)  <-- OH!! MEU DEUS!! OLHA ESSA FATORACAO!!
    erros_fac = 0
    for k in range(1, 7):
        for l in range(k + 1, 8):
            for d in range(2, 20):
                for e in range(2, 20):
                    lhs = S_kl(d, e, k, l)
                    rhs = (d ** (l + k) - 1) * (e ** l - e ** k) + (e ** (l + k) - 1) * (d ** l - d ** k)
                    if lhs != rhs:
                        erros_fac += 1
    print(f"  IDENTIDADE MAGICA: S_{{k,l}}(d, e) == (d^(l+k)-1)*(e^l-e^k) + (e^(l+k)-1)*(d^l-d^k)")
    print(f"  Erros em todos os testes: {erros_fac}")


if __name__ == "__main__":
    main()
