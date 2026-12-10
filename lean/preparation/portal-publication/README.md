# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lo Monaco et al., Conjecture 1 on maximal entanglement in stabilizer measurements

## Original statement

    For all numbers $n,m\in\mathbb{N}$ of data and ancillary qubits and every normalized pure ancillary state $|\psi\rangle$ on the $m$ ancillary qubits, is there a stabilizer measurement basis $B$ on the joint system that is maximally entangled across the data–ancilla split and attains the greatest possible $s_\mu$ for this same $|\psi\rangle$? In symbols, the conjecture asks for such a basis $B$ satisfying $s_\mu(\psi,B')\leq s_\mu(\psi,B)$ for every stabilizer measurement basis $B'$ on those $n+m$ qubits.

## Source or original work

    Gabriele Lo Monaco, Salvatore Lorenzo, Alessandro Ferraro, Mauro Paternostro, G. Massimo Palma and Luca Innocenti, The non-stabilizerness cost of quantum state estimation, arXiv:2510.00157v2 (27 October 2025), DOI 10.48550/arXiv.2510.00157. §IV, Conjecture 1, printed and PDF p. 8, under “Maximal sµ and entanglement”.

## Definitions and assumptions

    A stabilizer measurement basis $B=(|\Phi_b\rangle)_b$ is an orthonormal basis of joint eigenvectors of a subgroup $S$ of the $(n+m)$-qubit Pauli group that is maximal among abelian subgroups excluding $-I$. The Pauli group consists of Pauli products with scalar phases $\{\pm 1,\pm i\}$. For fixed $|\psi\rangle$, the effects on the data register are
    
    $$
    \mu_b=(I\otimes\langle\psi|)\,|\Phi_b\rangle\langle\Phi_b|\,(I\otimes|\psi\rangle),\qquad
    s_\mu(\psi,B)=\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{\mu_b\}_b.
    $$
    
    Let $S_n$ and $S_m$ be the subgroups of $S$ supported on the data and ancilla registers, respectively. The dimension of each subgroup is the base-two logarithm of its order. The entanglement parameter $p$ satisfies $2p=n+m-\dim S_n-\dim S_m$. Maximal entanglement means $p=\min(n,m)$.
