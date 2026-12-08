"""
Passo 1 concreto da via Alpoge (theta lifts / funcao theta de Siegel-Narain em O(2,2))
acoplada a Costura de Determinante ad - bc = -2.

Testamos:
1. A decomposicao da camada det(g) = ad - bc = -2 (1 <= a < d, 1 <= b < c) na bola
   de Frobenius ||g||_F^2 = a^2 + b^2 + c^2 + d^2 <= X (o corte natural de Siegel-Narain).
2. A soma de Liouville T_SN(X) = sum lam(a)*lam(b) e a soma completa U_SN(X) = sum lam(a)*lam(b)*lam(c)*lam(d)
   na bola de Frobenius, comparando com os gemeos PP(X) dentro da mesma bola.
3. O efeito das derivadas da funcao theta (inserindo pesos ||g||_F^{2k} / e^{-y ||g||_F^2},
   analogo aos pesos T_n = Theta^(n)(0) de Alpoge) na separacao entre PP, PE/EP e EE.
"""
import math


def sieve_liouville_and_prime(N):
    lam = [1] * (N + 1)
    is_prime = [True] * (N + 1)
    is_prime[0] = is_prime[1] = False
    spf = list(range(N + 1))
    for i in range(2, int(N**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for n in range(2, N + 1):
        p = spf[n]
        is_prime[n] = (p == n)
        lam[n] = -lam[n // p]
    return lam, is_prime


def main():
    X_max = 400_000
    M_max = int(math.isqrt(X_max)) + 2
    # Como a^2 + b^2 + c^2 + d^2 <= X_max, todos a, b, c, d <= sqrt(X_max) ~ 632!
    # E n = a*d <= X_max / 2 = 200,000!
    lam, is_prime = sieve_liouville_and_prime(X_max)

    # Enumerar todas as matrizes g = [[a, b], [c, d]] com 1 <= a < d, 1 <= b < c,
    # ad - bc = -2, e ||g||_F^2 = a^2 + b^2 + c^2 + d^2 <= X_max.
    # Estrategia rapida: iterar n = a*d <= X_max // 2? Melhor: iterar d, c <= M_max
    # Nao, mais rapido ainda: para cada n = a*d <= X_max//2, fatorar n e n+2!
    # Com n <= 200,000, precomputar divisores e instantaneo!
    N_lim = X_max // 2 + 2
    divs = [[] for _ in range(N_lim + 3)]
    for d in range(1, M_max + 1):
        for m in range(d * d + d, N_lim + 3, d):
            # d < m/d <=> d^2 < m
            divs[m].append(d)

    # Agora varremos n = 1 .. N_lim
    # Para cada a in divs[n] (com d = n//a > a) e b in divs[n+2] (com c = (n+2)//b > b):
    # ||g||_F^2 = a^2 + d^2 + b^2 + c^2
    Xs = [10_000, 50_000, 100_000, 200_000, 400_000]
    stats = {X: {"total": 0, "PP": 0, "PE_EP": 0, "EE": 0, "T_ab": 0, "U_abcd": 0,
                 "T_ab_noPP": 0, "U_noPP": 0} for X in Xs}

    # Tambem guardar lista para pesos de derivada theta ||g||_F^{2k} exp(-y ||g||_F^2)
    frob_by_class = {"PP": [], "PE_EP": [], "EE": [], "OTHER": []}

    for n in range(1, N_lim + 1):
        da_list = divs[n]
        db_list = divs[n + 2]
        if not da_list or not db_list:
            continue
        p_n = is_prime[n]
        p_n2 = is_prime[n + 2]
        for a in da_list:
            d = n // a
            if d > M_max:
                continue
            ad2 = a * a + d * d
            if ad2 >= X_max:
                continue
            la = lam[a]
            ld = lam[d]
            for b in db_list:
                c = (n + 2) // b
                if c > M_max:
                    continue
                frob = ad2 + b * b + c * c
                if frob > X_max:
                    continue
                lb = lam[b]
                lc = lam[c]
                lab = la * lb
                labcd = lab * lc * ld

                is_PP = (a == 1 and b == 1 and p_n and p_n2)
                is_PE_EP = ((a == 1 and p_n and b > 1 and is_prime[b] and is_prime[c]) or
                            (b == 1 and p_n2 and a > 1 and is_prime[a] and is_prime[d]))
                is_EE = (a > 1 and b > 1 and is_prime[a] and is_prime[d] and is_prime[b] and is_prime[c])

                if is_PP:
                    frob_by_class["PP"].append((frob, lab, labcd))
                elif is_PE_EP:
                    frob_by_class["PE_EP"].append((frob, lab, labcd))
                elif is_EE:
                    frob_by_class["EE"].append((frob, lab, labcd))
                else:
                    frob_by_class["OTHER"].append((frob, lab, labcd))

                for X in Xs:
                    if frob <= X:
                        st = stats[X]
                        st["total"] += 1
                        if is_PP:
                            st["PP"] += 1
                        elif is_PE_EP:
                            st["PE_EP"] += 1
                        elif is_EE:
                            st["EE"] += 1
                        st["T_ab"] += lab
                        st["U_abcd"] += labcd
                        if not is_PP:
                            st["T_ab_noPP"] += lab
                            st["U_noPP"] += labcd

    print("=== 1. CAMADA det(g) = ad - bc = -2 NA BOLA DE FROBENIUS ||g||_F^2 <= X ===")
    print(f"{'X':>8s} | {'total':>8s} | {'PP':>5s} | {'PE+EP':>6s} | {'EE':>6s} | {'T_ab':>8s} | {'U_abcd':>8s} | {'T_ab/PP':>8s} | {'U/total':>9s}")
    for X in Xs:
        st = stats[X]
        ratio_T = st["T_ab"] / st["PP"] if st["PP"] else 0.0
        ratio_U = st["U_abcd"] / st["total"] if st["total"] else 0.0
        print(f"{X:8d} | {st['total']:8d} | {st['PP']:5d} | {st['PE_EP']:6d} | {st['EE']:6d} | "
              f"{st['T_ab']:+8d} | {st['U_abcd']:+8d} | {ratio_T:+8.2f} | {ratio_U:+9.5f}")

    print("\n=== 2. PESOS DE DERIVADA THETA (||g||_F^2)^k * exp(-y * ||g||_F^2) EM y = 2e-5 ===")
    y = 2e-5
    for k in [0, 1, 2, 4, 8]:
        sums = {}
        for cls, arr in frob_by_class.items():
            s = 0.0
            s_u = 0.0
            for frob, lab, labcd in arr:
                w = ((frob * y) ** k) * math.exp(-y * frob)
                s += w
                s_u += w * labcd
            sums[cls] = (s, s_u)
        tot_w = sum(v[0] for v in sums.values())
        tot_u = sum(v[1] for v in sums.values())
        print(f"  k = {k:2d}: frac(PP) = {sums['PP'][0]/tot_w:.5f} | frac(PE+EP) = {sums['PE_EP'][0]/tot_w:.5f} | "
              f"frac(EE) = {sums['EE'][0]/tot_w:.5f} | frac(OTHER) = {sums['OTHER'][0]/tot_w:.5f} | "
              f"sum(lam_4*w)/sum(w) = {tot_u/tot_w:+.5f}")

    print("\n=== 3. CONTRACTE DE SINAIS EM U_abcd = lam(a)lam(b)lam(c)lam(d) = lam(n)lam(n+2) ===")
    print("  Nota estrutural exata:")
    print("  Em TODA matriz g com ad = n e bc = n+2:")
    print("    lam(a)*lam(b)*lam(c)*lam(d) = lam(a*d)*lam(b*c) = lam(n)*lam(n+2)!")
    print("  Logo:")
    print("    - Em PP: lam(n)*lam(n+2) = (-1)*(-1) = +1")
    print("    - Em EE: lam(n)*lam(n+2) = (+1)*(+1) = +1  (MESMO SINAL!)")
    print("    - Em PE/EP: lam(n)*lam(n+2) = (-1)*(+1) = -1")


if __name__ == "__main__":
    main()
