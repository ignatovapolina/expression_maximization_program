#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <float.h>
#include <math.h>

#define MAX_EXPRESSION_LENGTH 1024
#define MAX_OPERANDS 12
#define MAX_NUMBER_LENGTH 64

typedef enum {
    ERROR_OK, ERROR_INPUT, ERROR_SYNTAX, ERROR_DIVISION_ZERO,
    ERROR_OVERFLOW, ERROR_MEMORY, ERROR_TREE
} ErrorCode;

typedef struct {
    ErrorCode code;
    const char *message;
} ErrorInfo;

typedef struct {
    long double numbers[MAX_OPERANDS];
    char number_text[MAX_OPERANDS][MAX_NUMBER_LENGTH];
    char operators[MAX_OPERANDS - 1];
    int count;
} Expression;

typedef struct {
    long double value;
    int split, left_state, right_state;
} ValueState;

typedef struct {
    ValueState *items;
    size_t count, capacity;
} StateList;

typedef struct {
    StateList cells[MAX_OPERANDS][MAX_OPERANDS];
} DPTable;

typedef struct TreeNode {
    long double value;
    char operation;
    int operand_index;
    struct TreeNode *left, *right;
} TreeNode;

static ErrorInfo make_error(ErrorCode code, const char *message)
{
    ErrorInfo error = {code, message};
    return error;
}

static const char *get_error_message(ErrorCode code)
{
    switch (code) {
        case ERROR_INPUT: return "Не удалось прочитать выражение.";
        case ERROR_SYNTAX: return "Некорректная запись выражения.";
        case ERROR_DIVISION_ZERO: return "Деление на ноль недопустимо: после операции / указано число 0.";
        case ERROR_OVERFLOW: return "Результат вычисления выходит за допустимый диапазон.";
        case ERROR_MEMORY: return "Не удалось выделить память.";
        case ERROR_TREE: return "Не удалось восстановить расстановку скобок.";
        default: return "";
    }
}

static void print_error(ErrorInfo error)
{
    if (error.code != ERROR_OK)
        printf("Ошибка: %s\n", error.message);
}

static ErrorInfo parse_expression(const char *text, Expression *expression)
{
    size_t position = 0;
    int expect_number = 1;
    expression->count = 0;

    while (isspace((unsigned char)text[position]))
        position++;

    if (text[position] == '\0')
        return make_error(ERROR_SYNTAX, "Выражение не должно быть пустым.");

    while (text[position] != '\0') {
        if (isspace((unsigned char)text[position])) {
            position++;
        } else if (expect_number) {
            if (!isdigit((unsigned char)text[position]))
                return make_error(ERROR_SYNTAX, "Ожидалось целое неотрицательное число.");
            if (expression->count >= MAX_OPERANDS)
                return make_error(ERROR_INPUT, "Поддерживается не более 12 чисел.");

            size_t start = position;
            long double number = 0.0L;
            while (isdigit((unsigned char)text[position])) {
                int digit = text[position] - '0';
                if (number > (LDBL_MAX - digit) / 10.0L)
                    return make_error(ERROR_OVERFLOW, get_error_message(ERROR_OVERFLOW));
                number = number * 10.0L + digit;
                position++;
            }

            size_t token_length = position - start;
            if (token_length >= MAX_NUMBER_LENGTH)
                return make_error(ERROR_INPUT, "Слишком длинная запись числа.");

            memcpy(expression->number_text[expression->count], text + start, token_length);
            expression->number_text[expression->count][token_length] = '\0';
            expression->numbers[expression->count++] = number;
            expect_number = 0;
        } else {
            char operation = text[position];
            if (operation != '+' && operation != '-' && operation != '*' && operation != '/')
                return make_error(ERROR_SYNTAX, "Допускаются только операции +, -, * и /.");
            expression->operators[expression->count - 1] = operation;
            position++;
            expect_number = 1;
        }
    }

    if (expect_number)
        return make_error(ERROR_SYNTAX, "Выражение заканчивается операцией или содержит пропуск.");

    for (int index = 0; index < expression->count - 1; index++) {
        if (expression->operators[index] == '/' && expression->numbers[index + 1] == 0.0L)
            return make_error(ERROR_DIVISION_ZERO, get_error_message(ERROR_DIVISION_ZERO));
    }

    return make_error(ERROR_OK, "");
}

static int calculate_operation(long double left, long double right,
                               char operation, long double *result)
{
    switch (operation) {
        case '+': *result = left + right; break;
        case '-': *result = left - right; break;
        case '*': *result = left * right; break;
        case '/':
            if (right == 0.0L) return 0;
            *result = left / right;
            break;
        default: return -1;
    }
    return isfinite(*result) ? 1 : -1;
}

static int add_state(StateList *list, ValueState state)
{
    if (list->count == list->capacity) {
        size_t new_capacity = list->capacity == 0 ? 16 : list->capacity * 2;
        ValueState *new_items = realloc(list->items, new_capacity * sizeof(*new_items));
        if (new_items == NULL) return 0;
        list->items = new_items;
        list->capacity = new_capacity;
    }
    list->items[list->count++] = state;
    return 1;
}

static void free_tables(DPTable *table, int count)
{
    for (int left = 0; left < count; left++)
        for (int right = left; right < count; right++) {
            free(table->cells[left][right].items);
            table->cells[left][right] = (StateList){0};
        }
}

static ErrorInfo calculate_tables(const Expression *expression, DPTable *table)
{
    memset(table, 0, sizeof(*table));

    for (int operand = 0; operand < expression->count; operand++) {
        ValueState state = {expression->numbers[operand], -1, -1, -1};
        if (!add_state(&table->cells[operand][operand], state)) {
            free_tables(table, expression->count);
            return make_error(ERROR_MEMORY, get_error_message(ERROR_MEMORY));
        }
    }

    for (int length = 2; length <= expression->count; length++) {
        for (int left = 0; left <= expression->count - length; left++) {
            int right = left + length - 1;
            StateList *current = &table->cells[left][right];
            int division_zero = 0, overflow = 0;

            for (int split = left; split < right; split++) {
                StateList *left_list = &table->cells[left][split];
                StateList *right_list = &table->cells[split + 1][right];

                for (size_t li = 0; li < left_list->count; li++)
                    for (size_t ri = 0; ri < right_list->count; ri++) {
                        long double value;
                        int status = calculate_operation(left_list->items[li].value,
                            right_list->items[ri].value, expression->operators[split], &value);
                        if (status == 0) {
                            division_zero = 1;
                        } else if (status < 0) {
                            overflow = 1;
                        } else {
                            ValueState state = {value, split, (int)li, (int)ri};
                            if (!add_state(current, state)) {
                                free_tables(table, expression->count);
                                return make_error(ERROR_MEMORY, get_error_message(ERROR_MEMORY));
                            }
                        }
                    }
            }

            if (current->count == 0) {
                free_tables(table, expression->count);
                if (division_zero)
                    return make_error(ERROR_DIVISION_ZERO, "Нет допустимой расстановки скобок: деление на ноль.");
                if (overflow)
                    return make_error(ERROR_OVERFLOW, get_error_message(ERROR_OVERFLOW));
                return make_error(ERROR_SYNTAX, "Не удалось вычислить ни один вариант выражения.");
            }
        }
    }
    return make_error(ERROR_OK, "");
}

static TreeNode *create_tree_node(long double value, char operation, int operand_index,
                                  TreeNode *left, TreeNode *right)
{
    TreeNode *node = malloc(sizeof(*node));
    if (node == NULL) return NULL;
    node->value = value;
    node->operation = operation;
    node->operand_index = operand_index;
    node->left = left;
    node->right = right;
    return node;
}

static void free_tree(TreeNode *node)
{
    if (node != NULL) {
        free_tree(node->left);
        free_tree(node->right);
        free(node);
    }
}

static TreeNode *build_tree(const Expression *expression, const DPTable *table,
                            int left, int right, int state_index)
{
    const StateList *list = &table->cells[left][right];
    if (state_index < 0 || (size_t)state_index >= list->count) return NULL;

    const ValueState *state = &list->items[state_index];
    if (left == right)
        return create_tree_node(state->value, '\0', left, NULL, NULL);

    TreeNode *left_node = build_tree(expression, table, left, state->split, state->left_state);
    if (left_node == NULL) return NULL;
    TreeNode *right_node = build_tree(expression, table, state->split + 1, right, state->right_state);
    if (right_node == NULL) {
        free_tree(left_node);
        return NULL;
    }

    TreeNode *node = create_tree_node(state->value, expression->operators[state->split],
                                     -1, left_node, right_node);
    if (node == NULL) {
        free_tree(left_node);
        free_tree(right_node);
    }
    return node;
}

static void print_tree(const TreeNode *node, const Expression *expression)
{
    if (node->operation == '\0') {
        printf("%s", expression->number_text[node->operand_index]);
        return;
    }
    printf("(");
    print_tree(node->left, expression);
    printf("%c", node->operation);
    print_tree(node->right, expression);
    printf(")");
}

static ErrorInfo find_maximum(const Expression *expression, const DPTable *table,
                              TreeNode **root, long double *maximum)
{
    const StateList *results = &table->cells[0][expression->count - 1];
    if (results->count == 0)
        return make_error(ERROR_TREE, get_error_message(ERROR_TREE));

    size_t maximum_index = 0;
    for (size_t index = 1; index < results->count; index++)
        if (results->items[index].value > results->items[maximum_index].value)
            maximum_index = index;

    *maximum = results->items[maximum_index].value;
    *root = build_tree(expression, table, 0, expression->count - 1, (int)maximum_index);
    if (*root == NULL)
        return make_error(ERROR_TREE, get_error_message(ERROR_TREE));
    return make_error(ERROR_OK, "");
}

static void run_expression_maximization_program(void)
{
    char text[MAX_EXPRESSION_LENGTH];
    Expression expression;
    DPTable table;
    TreeNode *root = NULL;
    long double maximum;

    printf("Введите арифметическое выражение: ");
    if (fgets(text, sizeof(text), stdin) == NULL) {
        print_error(make_error(ERROR_INPUT, get_error_message(ERROR_INPUT)));
        return;
    }

    size_t length = strlen(text);
    if (length > 0 && text[length - 1] == '\n') text[length - 1] = '\0';
    else if (!feof(stdin)) {
        int character;
        while ((character = getchar()) != '\n' && character != EOF) {}
        print_error(make_error(ERROR_INPUT, "Входное выражение слишком длинное."));
        return;
    }

    ErrorInfo error = parse_expression(text, &expression);
    if (error.code != ERROR_OK) { print_error(error); return; }

    error = calculate_tables(&expression, &table);
    if (error.code != ERROR_OK) { print_error(error); return; }

    error = find_maximum(&expression, &table, &root, &maximum);
    if (error.code != ERROR_OK) {
        print_error(error);
        free_tables(&table, expression.count);
        return;
    }

    printf("\nМаксимальное значение: %.10Lg\n", maximum);
    printf("Выражение со скобками: ");
    print_tree(root, &expression);
    printf("\n");

    free_tree(root);
    free_tables(&table, expression.count);
}

int main(void)
{
    run_expression_maximization_program()
    return 0;
}

