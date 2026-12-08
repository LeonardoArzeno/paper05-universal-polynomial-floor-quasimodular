"""
Fase A (Item 3): Teste de kernels cuspidais na camada det(g) = ad - bc = -2
(substituindo a bola de Frobenius ||g||_F^2 por pesos que amplificam a cuspide a = b = 1).

1. Kernel de altura hiperbolica / excentricidade E(g)^alpha = ((d/a)*(c/b))^alpha
   na camada det(g) = -2, ad = n <= X.
2. Versao cuspidal do operador L(n): L_s(n) = sum_{d|n, d^2 < n} lam(d) / d^s,
   e sua correlacao K_s(X) = sum_{n <= X} L_s(n) * L_s(n + 2).
3. Verificacao da separacao PP vs PE/EP vs EE vs OTHER sob o peso cuspidal.
"""
import math


def sieve_spf_lam(N):
    spf = list(range(N + 1))
    for i in range(2, int(N**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    lam = [1] * (N + 1)
    is_prime = [False] * (N + 1)
    for n in range(2, N + 1):
        p = spf[n]
        is_prime[n] = (p == n)
        lam[n] = -lam[n // p]
    return spf, lam, is_prime


def main():
    X = 50_000
    spf, lam, is_prime = sieve_spf_lam(X + 5)

    # Precomputar divisores d < sqrt(n)
    divs = [[] for _ in range(X + 3)]
    lim = int(math.isqrt(X + 2)) + 1
    for d in range(1, lim + 1):
        for m in range(d * d + d, X + 3, d):
            divs[m].append(d)

    print(f"=== 1. KERNEL CUSPIDAL DE EXCENTRICIDADE E(g)^alpha = ((d/a)*(c/b))^alpha (ad <= {X}) ===")
    # Na camada det(g) = -2 com ad = n <= X, bc = n + 2:
    # Para cada alpha, medimos frac(PP), frac(PE+EP), frac(EE), frac(OTHER)
    for alpha in [0.0, 0.5, 1.0, 2.0, 4.0]:
        w_cls = {"PP": 0.0, "PE_EP": 0.0, "EE": 0.0, "OTHER": 0.0}
        for n in range(1, X + 1):
            p_n = is_prime[n]
            p_n2 = is_prime[n + 2]
            # Usar peso normalizado por (n*(n+2))^(-alpha) = 1 / (a*b)^(2*alpha)
            # para evitar overflow e comparar na mesma escala de n!
            for a in divs[n]:
                d = n // a
                for b in divs[n + 2]:
                    c = (n + 2) // b
                    # E(g)^alpha / (n*(n+2))^alpha = 1 / (a*b)^(2*alpha)
                    w = (a * b) ** (-2.0 * alpha)
                    if a == 1 and b == 1 and p_n and p_n2:
                        w_cls["PP"] += w
                    elif ((a == 1 and p_n and b > 1 and is_prime[b] and is_prime[c]) or
                          (b == 1 and p_n2 and a > 1 and is_prime[a] and is_prime[d])):
                        w_cls["PE_EP"] += w
                    elif a > 1 and b > 1 and is_prime[a] and is_prime[d] and is_prime[b] and is_prime[c]:
                        w_cls["EE"] += w
                    else:
                        w_cls["OTHER"] += w
        tot = sum(w_cls.values())
        print(f"  alpha = {alpha:3.1f}: frac(PP)={w_cls['PP']/tot:.5f} | frac(PE+EP)={w_cls['PE_EP']/tot:.5f} | "
              f"frac(EE)={w_cls['EE']/tot:.5f} | frac(OTHER)={w_cls['OTHER']/tot:.5f}")

    print(f"\n=== 2. OPERADOR L_s(n) = sum_{{d|n, d^2 < n}} lam(d)/d^s E CORRELACAO K_s(X) (X = {X}) ===")
    n_twins = sum(1 for n in range(1, X + 1) if is_prime[n] and is_prime[n + 2])
    print(f"  Gemeos reais PP({X}) = {n_twins}")
    for s in [0.0, 0.25, 0.5, 1.0, 2.0]:
        Ls = [0.0] * (X + 3)
        for n in range(1, X + 3):
            acc = 0.0
            for d in divs[n]:
                acc += lam[d] * (d ** (-s))
            Ls[n] = acc
        Ks = sum(Ls[n] * Ls[n + 2] for n in range(1, X + 1))
        Ds = sum(Ls[n] * Ls[n] for n in range(1, X + 1))
        # Separar contribuicao de PP, compostos com a=b=1 (ou seja, n e n+2 impares?), etc.
        Ks_PP = sum(Ls[n] * Ls[n + 2] for n in range(1, X + 1) if is_prime[n] and is_prime[n + 2])
        print(f"  s = {s:4.2f}: D_s/X = {Ds/X:.5f} | K_s = {Ks:+11.2f} | K_s/X = {Ks/X:+.5f} | K_s/PP = {Ks/n_twins:+.2f} | PP_contrib = {Ks_PP:.0f}")


if __name__ == "__main__":
    main()
