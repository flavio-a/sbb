open Assertions.Syntax


type value = BooleanV of bool | IntegerV of int | RealV of float

val probability_of_outcome : distribution -> value -> float