


resolve(Conj, Resolvent, Unifier) :-
    select(D, Conj, Conj0), select(E, Conj0, Conj1),
    select(X, D, D0), select(not(Y), E, E0),
    unifiable(X, Y, Unifier),
    append(D0, E0, Resolvent).


factor(Conj, Unifier) :- 
    member(D, Conj),
    select(X, D, D0), select(Y, D0, D1),
    unifiable(X, Y, Unifier).


