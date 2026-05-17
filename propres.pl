:- op(1000, xfy, #).
:- op(900, xfx, €).
:- op(300, xfx, \/).
:- op(300, xfx, /\).
:- op(200, fy, neg).

%membership
El € Set :- member(El, Set).
%membership and rest.
El € Set/Rest :- select(El, Set, Rest).

expand(P, Ps, Res, N, [Cl|Ps], Res) :-
    Cl € P,
    \+ (Cl € Ps),
    X \/ Y € Cl/Clr, 
    N = [[X, Y | Clr] | P].

expand(P, Ps, Res, N, [Cl|Ps], Res) :-
    Cl € P,
    \+ (Cl € Ps),
    X /\ Y € Cl/Clr,
    N = [[X|Clr], [Y|Clr] | P ].

expand(P, Ps, Res, N, [Cl|Ps], Res) :-
    Cl € P,
    \+ (Cl € Ps),
    neg (X /\ Y) € Cl/Clr,
    N = [[(neg X) \/ (neg Y) | Clr] | P ].

expand(P, Ps, Res, N, [Cl|Ps], Res) :-
    Cl € P,
    \+ (Cl € Ps),
    neg (X \/ Y) € Cl/Clr,
    N = [[(neg X) /\ (neg Y) | Clr] | P ].

expand(P, Ps, Res, N, [Cl|Ps], Res) :-
    Cl € P,
    \+ (Cl € Ps),
    neg neg X € Cl/Clr,
    N = [[X|Clr] | P].

resolve(P, Ps, Res, N, Ps, [C-D|Res]) :-
    C € P/Pr, D € Pr, 
    \+ (C-D € Res),
    neg X € C/Cr,
    X € D/Dr,
    union(Cr, Dr, Resolved),
    N = [Resolved|P].

drive(F, N) :-
    expand([[F]], [], [], N, Seen, Res),
    .

